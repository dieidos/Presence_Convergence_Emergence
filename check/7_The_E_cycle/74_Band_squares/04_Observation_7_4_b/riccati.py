# The block LDLᵀ elimination |A| = B2 in action: the band of three wheels is eliminated wheel by wheel; the state is the
# 2×2 Schur complement on the last two wheels (the interface). Q_{k+1} = Riccati(Q_k, local block).
# Reads data/weil_scale.json (shared with band.py, high.py, high2.py).
import os
import json, numpy as np
def run(B, Q0):
    n=len(B); Q=np.array(Q0,float); traj=[Q.copy()]; piv=[]
    for k in range(2,n):
        # add wheel k: joint matrix on (k-2,k-1,k) = [[Q, c],[c^T, d]], with coupling only to the two interface wheels
        c=np.array([B[k-2][k],B[k-1][k]]); d=B[k][k]
        piv.append(d-c@np.linalg.solve(Q,c))     # new pivot (last Schur complement of wheel k)
        # eliminate wheel k-2: Schur onto (k-1,k)
        J=np.zeros((3,3)); J[:2,:2]=Q; J[:2,2]=c; J[2,:2]=c; J[2,2]=d
        Q=J[1:,1:]-np.outer(J[1:,0],J[0,1:])/J[0,0]
        traj.append(Q.copy())
    return np.array(piv), traj
s=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'weil_scale.json')))
for st in s['stretches']+s['windows'][::4]:
    W=np.array(st['w']); n=len(W); I,J=np.indices((n,n)); B=np.where(abs(I-J)<3,W,0)
    pa,ta=run(B,B[:2,:2]); pb,tb=run(B,B[:2,:2]*50.0)   # two very different starting points
    dist=[np.linalg.norm(x-y)/np.linalg.norm(x) for x,y in zip(ta,tb)]
    k10=next((i for i,d in enumerate(dist) if d<1e-6),None)
    print('T',round(st['T']),'n',n,'min pivot %.4f'%pa.min(),'lam_min(band) %.4f'%np.linalg.eigvalsh(B)[0],
          'forgets start (rel diff<1e-6) after',k10,'wheels; rel diff at 10 wheels %.1e'%dist[min(10,len(dist)-1)])
