"""Product–heat identity of the three theorems, on the twenty certified windows (zeros from data/weil_windows_zeros.json).
E1  round trip: C_k (products, S -> S/sqrt k) then E_sigma (heat, S/sqrt k -> S) gives back k_S.
E2  threshold Lambda_R(delta) of a planted world (pair x0 +- i delta); admissible half-line; scaling law.
E3  product–heat identity: threshold where Convergence (descent by products) sees the deviation
    = threshold where Emergence (ascent by heat, numerical convolution only) restores positivity.
"""
import os
import json, math, sys, numpy as np
from scipy.signal import fftconvolve
HERE=os.path.dirname(os.path.abspath(__file__))
W=json.load(open(os.path.join(HERE, '..', '..', '..', 'data', 'weil_windows_zeros.json')))
def mid(w):
    z=np.array(w['zeros']); m=0.5*sum(w['window']); i=int(np.argmin(abs(z-m))); return z,i
def kS(real,pair,c,S):
    c=np.asarray(c,float)
    v=np.exp(-((real[:,None]-c[None,:])/S)**2).sum(0)
    x0,d=pair; u=x0-c
    return v+2*np.exp((d*d-u*u)/S**2)*np.cos(2*u*d/S**2)
def world(w,delta):
    z,i=mid(w); real=np.delete(z,i); return real,(z[i],delta),z[i],float(np.min(abs(real-z[i])))
def heat(f,grid,sigma,S1,S2):
    h=grid[1]-grid[0]; m=int(np.ceil(8*sigma/h)); t=np.arange(-m,m+1)*h
    return S2/(math.sqrt(math.pi)*S1*sigma)*fftconvolve(f,np.exp(-(t/sigma)**2),mode='same')*h
def minK(real,pair,x0,S):
    return float(kS(real,pair,np.linspace(x0-4,x0+4,8001),S).min())
def lamR(real,pair,x0,lo=0.005,hi=3.0):
    for _ in range(50):
        m=0.5*(lo+hi)
        if minK(real,pair,x0,m)>=0: hi=m
        else: lo=m
    return hi
out={}
E1=[]
for w in W:
    for delta in (0.1,0.3):
        real,pair,x0,d=world(w,delta)
        for S in (0.3,0.6):
            for k in (2,4,8):
                Sk=S/math.sqrt(k); sig=math.sqrt(S*S-Sk*Sk)
                grid=np.arange(x0-8-12*sig,x0+8+12*sig,min(Sk,sig)/40)
                back=heat(kS(real,pair,grid,Sk),grid,sig,Sk,S)
                cc=np.abs(grid-x0)<3
                direct=kS(real,pair,grid[cc],S)
                E1.append(float(np.max(np.abs(back[cc]-direct)/(1+np.abs(direct)))))
out["E1_max_rel_err"]=max(E1); out["E1_cases"]=len(E1)
print("E1 round trip:", max(E1), len(E1))
rows=[]
for w in W:
    for delta in [0.01,0.02,0.05,0.1,0.2,0.3,0.5]:
        real,pair,x0,d=world(w,delta)
        L=lamR(real,pair,x0)
        ok=all(minK(real,pair,x0,s)>=0 for s in np.linspace(L*1.0001,3,40))
        rows.append(dict(window=w['window'],delta=delta,d=d,LambdaR=L,ratio=L/math.sqrt(2*d*delta/math.pi),halfline=ok))
R=np.array([r['ratio'] for r in rows])
sl=np.polyfit(np.log([r['delta'] for r in rows]),np.log([r['LambdaR']/math.sqrt(r['d']) for r in rows]),1)[0]
out.update(E2=rows,E2_ratio=dict(median=float(np.median(R)),q1=float(np.percentile(R,25)),q3=float(np.percentile(R,75)),min=float(R.min()),max=float(R.max())),E2_slope=float(sl),E2_halfline=all(r['halfline'] for r in rows))
print("E2", out["E2_ratio"], "slope", sl, "half-line", out["E2_halfline"])
ag=[]
for w in W:
    for delta in (0.05,0.2,0.5):
        real,pair,x0,d=world(w,delta)
        L=lamR(real,pair,x0)
        kk=1
        while minK(real,pair,x0,2/math.sqrt(kk))>=0: kk+=1
        lo,hi=2/math.sqrt(kk),2/math.sqrt(kk-1)
        S=max(0.06,delta/4); grid=np.arange(x0-9,x0+9,0.002); f=kS(real,pair,grid,S); inner=np.abs(grid-x0)<4
        it=0
        while f[inner].min()<0 and it<400:
            it+=1
            S2=S*1.02; f=heat(f,grid,math.sqrt(S2*S2-S*S),S,S2); S=S2
        ag.append(dict(window=w['window'],delta=delta,LambdaR=L,conv=[lo,hi],emerg=S,conv_ok=lo<=L<=hi,emerg_ok=L<=S<=L*1.0201+1e-9))
        print(f" {w['window']} delta={delta}: Lambda_R={L:.4f} C in [{lo:.4f},{hi:.4f}] E={S:.4f}", flush=True)
out["E3"]=ag; out["E3_agree"]=sum(a['conv_ok'] and a['emerg_ok'] for a in ag)
print("E3 agreement", out["E3_agree"], "/", len(ag))
json.dump(out,open(os.path.join(HERE,'product_heat.json'),'w'),indent=1)
