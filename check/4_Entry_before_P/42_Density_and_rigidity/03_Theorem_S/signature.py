# Signature: the trace counts the zeros, the signature counts the off-line pairs.
# Translates g_S(z-c) at T≈300 (S = 0.55Δ), one translate per mean gap plus a margin; r zeros are moved off
# the line (γ -> γ ± iδ, δ = 0.3) and the negative and positive eigenvalues of W = Re Σ_ρ G G are counted.
import os
HERE = os.path.dirname(os.path.abspath(__file__))
import numpy as np, json
g=np.load(os.path.join(HERE, '..', '..', '..', 'data', 'gammas.npy')); T=300.0; D=2*np.pi/np.log(T/(2*np.pi)); S=0.55*D
n0=int(np.searchsorted(g,T)); seg=g[n0:n0+24]
C=np.linspace(seg[0]-2*D,seg[-1]+2*D,40)           # more translates than zeros seen
near=g[(g>C[0]-4*S)&(g<C[-1]+4*S)]
def W_of(moved,delta=0.3):
    W=np.zeros((len(C),len(C)))
    for i,z in enumerate(near):
        if i in moved:
            for zc in (z-1j*delta, z+1j*delta):
                a=np.exp(-(zc-C)**2/(2*S*S)); W+=np.real(np.outer(a,a))
        else:
            a=np.exp(-(z-C)**2/(2*S*S)); W+=np.outer(a,a)
    return W
out=[]
for r in (0,1,2,3,4,5):
    moved=set(range(3,3+3*r,3))
    ev=np.linalg.eigvalsh(W_of(moved)); tol=1e-9*ev[-1]
    out.append(dict(pairs=r,zeros_seen=len(near),positive=int((ev>tol).sum()),negative=int((ev<-tol).sum()),lam_min=float(ev[0])))
    print(out[-1])
json.dump(out,open(os.path.join(HERE, 'signature.json'),'w'),indent=1)
