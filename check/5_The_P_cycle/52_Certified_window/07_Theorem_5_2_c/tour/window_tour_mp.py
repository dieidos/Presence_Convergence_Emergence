"""One tour of the window theorem, with no posited step and no assumption on the libm: python3 window_tour_mp.py PHASES H L theta_mode S_top [S_start]
- cos, sin, exp: rtrig (Taylor + Lagrange, errors bounded by IEEE 754);
- in c: dyadic bisection of [H, H+L] until each piece is certified (it stops by itself as soon as
  the pointwise margin is positive; otherwise the width cannot be certified at this X);
- in S: from the top, the largest dyadic step Delta = 2^{-j} whose link m(b) - Delta*b*M_2(b-Delta) stays positive;
  S* is the last certified width before the first failure, which is reported too.
Parallel version (Linux: fork and sched_getaffinity); env STOP_AT: width at which to stop the chain."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
_sys.path.insert(1, _os.path.join(_os.path.dirname(_os.path.dirname(_os.path.dirname(_os.path.abspath(__file__)))), '01_Illustration_of_method'))   # rtrig.py, kept once
import numpy as np, math, json, sys, time
from common_tour import *
from rtrig import rcos, rsin, rexp_neg, err_trig, err_weight, gamma
fn=sys.argv[1]; H=int(sys.argv[2]); Lw=float(sys.argv[3]); mode=sys.argv[4]; Stop=float(sys.argv[5])
import glob
files=sorted(glob.glob(fn),key=lambda f:(len(f),f)) if '*' in fn else [fn]
Lg=[];Lam=[];ph0=[];AW=[];rad=0.0;X0=0
for f in files:
    d=np.load(f)
    if 'H' in d.files: assert int(d['H'])==H, f"phases of {f} computed at another height"
    if len(d['n'])==0: continue
    Lg.append(d['L']); Lam.append(d['Lam']); ph0.append(d['ph'])
    AW.append(d['Lam']/np.sqrt(d['n'].astype(float)))   # Lambda(n)/sqrt(n): Lambda, sqrt, / rounded (counted in err_weight)
    rad=max(rad,float(d['rad'])); X0=max(X0,int(d['n'].max())); del d
Lg=np.concatenate(Lg); Lam=np.concatenate(Lam); ph0=np.concatenate(ph0); AW=np.concatenate(AW); N=len(Lg)
Lmax=float(Lg.max()); CH=2_000_000; nch=(N+CH-1)//CH
esum=(N+nch+2)*E52
psiX_low=float(np.sum(Lam))*(1-(N+2)*E52); del Lam
tag=fn.replace('*','').replace('.npz','')
th=theta(X0,mode); apsi=a_psi(); A0=(arb(H)/(2*arb.pi())).log()
eph=rad+E52*(2*math.pi+2*Lw*Lmax)                 # phase error per term (balls -> double, t*log n, sum)
EC,ES=err_trig((2*math.pi+Lw*Lmax)*(1+gamma(4))+rad)              # cos, sin certified on the whole interval of the arguments
SAFE=1e-12   # bounds the roundings of the budgets and of the final margin (terms <= 27, a few operations, u = 2^-53)
import os as _os
STOP_AT=float(_os.environ.get('STOP_AT','0'))   # width at which to stop the chain (0: until the first failure)
def weights(S,a,b): return AW[a:b]*rexp_neg((S*Lg[a:b])**2/4)
def moments(S):
    B=[0.0,0.0,0.0]
    for a in range(0,N,CH):
        w=weights(S,a,a+CH); l=Lg[a:a+CH]; B[0]+=w.sum(); B[1]+=(w*l).sum(); B[2]+=(w*l*l).sum()
    return B
def _evalP(args):
    S,ts=args
    P=np.zeros(len(ts)); D=np.zeros(len(ts))
    for a in range(0,N,CH):
        w=weights(S,a,a+CH); l=Lg[a:a+CH]; wl=w*l; p=ph0[a:a+CH]
        for i,t in enumerate(ts):
            x=p+t*l; P[i]+=rcos(x)@w; D[i]-=rsin(x)@wl
    return P,D
import multiprocessing as mpc, os
NPROC=len(os.sched_getaffinity(0))
def evalP(S,ts):
    """Same sum as the sequential version, the points t spread over the cores (the order of the sums per point is unchanged)."""
    ts=list(ts)
    if len(ts)<NPROC: return _evalP((S,ts))
    parts=[ts[i::NPROC] for i in range(NPROC)]
    with mpc.get_context('fork').Pool(NPROC) as pool: res=pool.map(_evalP,[(S,p) for p in parts])
    P=np.zeros(len(ts)); D=np.zeros(len(ts))
    for i in range(NPROC): P[i::NPROC]=res[i][0]; D[i::NPROC]=res[i][1]
    return P,D
def budgets(S):
    B0,B1,B2=moments(S); T0,T1,T2=tails(S,X0,psiX_low,th)
    wrel=err_weight((S*Lmax)**2/4)
    errP=B0*(eph+EC+wrel+esum)+T0
    errD=B1*(eph+ES+wrel+E53+esum)+T1
    M2=B2*(1+wrel+3*E52+esum)+T2
    kap=kappa_for(S,H+Lw,apsi,A0); cm=arb(H)-kap*arb(S)
    A=math.nextafter(float(((cm/(2*arb.pi())).log()-2/cm-eps_kappa(kap,S,H+Lw,apsi)-4*arb.pi().sqrt()/arb(S)*((arb('0.25')-arb(H)**2)/arb(S)**2).exp()).lower()),-math.inf)
    return dict(B0=B0,B1=B1,M2=M2,T0=T0,T1=T1,T2=T2,errP=errP,errD=errD,A=A,kappa=kap,wrel=wrel)
def M2full(S):
    B2=moments(S)[2]; wrel=err_weight((S*Lmax)**2/4)
    return B2*(1+wrel+3*E52+esum)+tails(S,X0,psiX_low,th)[2]
class Width:
    """One width S: evaluated points, dyadic intervals of [0, L] and their certified margins."""
    def __init__(self,S):
        self.S=S; self.bd=budgets(S); self.pts={}; self.ivs=[(0.0,Lw)]; self.margin={}; self.eval([0.0,Lw]); self.score()
    def pm(self,t): return self.bd['A']-2*(self.pts[t][0]+self.bd['errP'])-SAFE
    def eval(self,ts):
        ts=sorted(t for t in set(ts) if t not in self.pts)
        if ts:
            P,D=evalP(self.S,ts)
            for t,p,dd in zip(ts,P,D): self.pts[t]=(p,dd)
    def score(self):
        bd=self.bd
        for u,v in self.ivs:
            if (u,v) in self.margin: continue
            l=v-u          # dyadic t: exact in double
            bnd=min(self.pts[u][0]+abs(self.pts[u][1])*l, self.pts[v][0]+abs(self.pts[v][1])*l)+bd['M2']*l*l/2+bd['errP']+bd['errD']*l
            self.margin[(u,v)]=bd['A']-2*bnd-SAFE
    def pmin(self): return min(self.pm(t) for t in self.pts)
    def certified(self): return min(self.margin[iv] for iv in self.ivs)
    def refine(self,target):
        """Splits the intervals whose certified margin is <= target; False if a pointwise margin is <= target."""
        while True:
            if self.pmin()<=target: return False
            bad=[iv for iv in self.ivs if self.margin[iv]<=target]
            if not bad: return True
            keep=[iv for iv in self.ivs if self.margin[iv]>target]; new=[]
            for u,v in bad: m=(u+v)/2; new+=[(u,m),(m,v)]
            self.eval([m for (u,m) in new[::2]]); self.ivs=keep+new; self.score()
log=[]; t0=time.time()
Sb=float(sys.argv[6]) if len(sys.argv)>6 else Stop
wb=Width(Sb); assert wb.refine(0.0), "the top cannot be certified"
fail=None
while Sb>STOP_AT:
    j=1
    while True:
        Dl=2.0**-j; a=Sb-Dl
        if a>0:
            M2a=M2full(a); target=Dl*Sb*M2a
            if target<wb.pmin() and wb.refine(target): break
        j+=1
    log.append(dict(S=Sb,margin=wb.certified(),pmin=wb.pmin(),points=len(wb.pts),kappa=wb.bd['kappa'],T0=wb.bd['T0'],M2=wb.bd['M2'],A=wb.bd['A'],
                    next_step=Dl,link=wb.certified()-Dl*Sb*M2a)); print(log[-1],"t=",round(time.time()-t0),flush=True)
    wa=Width(a)
    if not wa.refine(0.0): fail=dict(S=a,pmin=wa.pmin(),points=len(wa.pts)); print("failure at",a,flush=True); break
    Sb,wb=a,wa
log.append(dict(S=Sb,margin=wb.certified(),pmin=wb.pmin(),points=len(wb.pts),kappa=wb.bd['kappa'],T0=wb.bd['T0'],M2=wb.bd['M2'],A=wb.bd['A']))
out=dict(X0=X0,N=N,theta_mode=mode,theta=float(th.upper()),err_cos=EC,err_sin=ES,a_psi=float(apsi.upper()),H=H,L=Lw,S_top=float(sys.argv[5]),
         S_star=Sb,first_failure=fail,worst_link=min(x.get('link',1e9) for x in log),chain=log)
json.dump(out,open(f'tour_{tag}_{mode}.json','w'),indent=1,default=float); print("S* =",Sb)
