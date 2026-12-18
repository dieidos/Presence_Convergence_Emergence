"""Law of S*(X). Pointwise sampled margins m(S)=A-2(max_t P_S^{(<=X)}+T_X(S)) (non-certifying, numpy cos).
Subsample n<=X from ../07_Theorem_5_2_c/phases.npz (written by phases.py in that folder).
Usage: python law_sx.py X1,X2,... TAG   -> law_sx_TAG.json"""
import os, sys, json, math, time
import numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '07_Theorem_5_2_c', 'tour'))
from common_tour import a_psi, kappa_for, eps_kappa, tails, theta, arb
D=os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '07_Theorem_5_2_c', 'tour')+os.sep
H=3000175332800; Lw=10.0
d=np.load(D+'phases.npz'); n=d['n']; Lg=d['L']; Lam=d['Lam']; ph=d['ph']
AW=Lam/np.sqrt(n.astype(float))
apsi=a_psi(); A0=(arb(H)/(2*arb.pi())).log()
def A(S):
    k=kappa_for(S,H+Lw,apsi,A0); cm=arb(H)-k*arb(S)
    return float(((cm/(2*arb.pi())).log()-2/cm-eps_kappa(k,S,H+Lw,apsi)).mid())
ts=np.arange(0,Lw+1e-9,1/64)
def maxP(N,Ss,CH=400000):
    P=np.zeros((len(ts),len(Ss)))
    for a in range(0,N,CH):
        b=min(N,a+CH); L=Lg[a:b]
        W=np.stack([AW[a:b]*np.exp(-(S*L)**2/4) for S in Ss],1)
        for i,t in enumerate(ts): P[i]+=np.cos(ph[a:b]+t*L)@W
    out=[]
    for j in range(len(Ss)):
        i=int(np.argmax(P[:,j])); y=P[:,j]
        if 0<i<len(ts)-1:   # parabolic refinement
            den=y[i-1]-2*y[i]+y[i+1]; out.append(float(y[i]-(y[i+1]-y[i-1])**2/(8*den)) if den<0 else float(y[i]))
        else: out.append(float(y[i]))
    return out, [float(ts[int(np.argmax(P[:,j]))]) for j in range(len(Ss))]
res={}
Xs=[int(x) for x in sys.argv[1].split(',')]
for X in Xs:
    t0=time.time(); N=int(np.searchsorted(n,X,side='right')); psiX=float(Lam[:N].sum())
    LX=math.log(X); g=math.sqrt(2/LX)
    Ss=list(np.round(np.linspace(g-0.06,g+0.03,19),5))
    mp,targ=maxP(N,Ss)
    rows=[]
    for S,m,ta in zip(Ss,mp,targ):
        a=A(S); TE=tails(S,X,psiX,theta(X,'E'),0)[0]; TR=tails(S,X,psiX,theta(X,'RS'),0)[0]
        rows.append(dict(S=float(S),maxP=m,tmax=ta,A=a,T_E=TE,T_RS=TR,m_E=a-2*(m+TE),m_RS=a-2*(m+TR)))
    def root(key):
        for x,y in zip(rows,rows[1:]):
            if x[key]<=0<y[key]: return x['S']+(y['S']-x['S'])*(-x[key])/(y[key]-x[key])
    res[X]=dict(N=N,psiX=psiX,sqrt2logX=g,root_E=root('m_E'),root_RS=root('m_RS'),secs=time.time()-t0,rows=rows)
    print(X,N,'root_E',res[X]['root_E'],'root_RS',res[X]['root_RS'],'sqrt(2/logX)',g,'t',round(time.time()-t0),flush=True)
    json.dump(res,open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f'law_sx_{sys.argv[2]}.json'),'w'),indent=1)
