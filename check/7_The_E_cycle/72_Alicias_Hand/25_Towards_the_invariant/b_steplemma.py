# (B) Step lemma, numerically. Normalised model: Gram points at the integers (x = theta(t)/pi),
# wheels at half-integers, width S = 0.55 mean spacings. ASSUMPTION (circular for RH): every zero
# is on the line, so W = 2 F^T F. Counting constraint: |N(x) - x| <= D on the window (Trudgian
# gives D ~ 5.7 at t = 1e9; real data |S(t)| < ~3). No Gram law imposed.
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import numpy as np, json, os
from scipy.optimize import minimize
from lib import step, band
here=os.path.dirname(os.path.abspath(__file__)); rng=np.random.default_rng(7)
S=0.55; NW=60; C=np.arange(NW)+0.5
def Wmat(z):
    F=np.exp(-(z[:,None]-C[None,:])**2/(2*S*S)); return 2*F.T@F
def cue(n_extra=20):
    M=NW+2*n_extra; U=np.linalg.qr(rng.normal(size=(M,M))+1j*rng.normal(size=(M,M)))[0]
    th=np.sort(np.angle(np.linalg.eigvals(U)))%(2*np.pi); th=np.sort(th); return th*M/(2*np.pi)-n_extra
def counting_dev(z,lo=0,hi=NW,grid=2000):
    # half the oscillation of N(x)-x on [lo,hi] = best |S|-type bound with free offset
    x=np.linspace(lo,hi,grid); N=np.searchsorted(np.sort(z),x); e=N-x; return float((e.max()-e.min())/2)
def riccati_band(W):
    B=band(W); Q=B[:2,:2]*1.0; piv=[]
    for k in range(2,NW):
        Q,p=step(Q,B[k-2][k],B[k-1][k],B[k][k]); piv.append(p)
        if p<=0: return np.array(piv),None
    return np.array(piv),Q
def stats(z,name):
    W=Wmat(z); B=band(W); piv,_=riccati_band(W)
    return dict(name=name,D=counting_dev(z),lam_full=float(np.linalg.eigvalsh(W)[0]),lam_band=float(np.linalg.eigvalsh(B)[0]),
                min_pivot=float(piv.min()),offband_norm=float(np.linalg.norm(W-B,2)))
def make_gap(z,x0,L):
    z=z.copy(); ins=(z>x0)&(z<x0+L); k=ins.sum(); idx=np.nonzero(ins)[0]
    z[idx[:k//2]]=x0-0.05*np.arange(1,k//2+1); z[idx[k//2:]]=x0+L+0.05*np.arange(1,k-k//2+1); return np.sort(z)
def make_cluster(z,x0,k,w=0.1):
    z=z.copy(); near=np.argsort(np.abs(z-x0))[:k]; z[near]=x0+w*np.linspace(-.5,.5,k); return np.sort(z)
out={'model':dict(S=S,wheels=NW)}
cases=[]
for t in range(20): cases.append(stats(cue(),'cue'))
for t in range(10):
    g=np.arange(-20,NW+20)+rng.uniform(0,1,NW+40); cases.append(stats(g,'gram_law_uniform'))
for L in [2,3,4,5,6,8]:
    for t in range(4): cases.append(stats(make_gap(cue(),27.3+rng.uniform(),L),'gap_L%d'%L))
for k in [3,4,6,8]:
    for t in range(4): cases.append(stats(make_cluster(cue(),30.0+rng.uniform(),k),'cluster_k%d'%k))
for L in [3,5,8]:
    for t in range(3):
        z=make_gap(cue(),24.0,L); z=make_cluster(z,24.0+L+1.5,6); cases.append(stats(z,'gap%d+cluster6'%L))
out['cases']=cases
# summary per family
fam={}
for c in cases: fam.setdefault(c['name'],[]).append(c)
summ={k:dict(n=len(v),Dmax=max(x['D'] for x in v),lam_band_min=min(x['lam_band'] for x in v),lam_full_min=min(x['lam_full'] for x in v),
             min_pivot_min=min(x['min_pivot'] for x in v),offband_max=max(x['offband_norm'] for x in v)) for k,v in fam.items()}
out['summary']=summ
for k,v in summ.items(): print('%-18s n=%2d Dmax=%.2f lam_band_min=% .2e lam_full_min=%.2e min_pivot_min=% .2e offband=%.2e'%(k,v['n'],v['Dmax'],v['lam_band_min'],v['lam_full_min'],v['min_pivot_min'],v['offband_max']),flush=True)

# adversarial optimisation: move the zeros of a 16-spacing window (on the line) to minimise lam_min(band)
# relative to the diagonal scale, under |N(x)-x| <= D (penalty)
def adversary(D,seed):
    r=np.random.default_rng(seed); z0=cue(); lo,hi=22,38; mov=(z0>lo)&(z0<hi); zf=z0[~mov]; x0=z0[mov]
    def obj(x):
        z=np.sort(np.concatenate([zf,x])); B=band(Wmat(z)); lam=np.linalg.eigvalsh(B[18:42,18:42])[0]
        pen=max(0,counting_dev(z,lo-2,hi+2,400)-D); return lam+10*pen**2
    best=None
    for rs in range(3):
        x=x0+r.normal(scale=0.3,size=len(x0)); res=minimize(obj,x,method='Powell',options=dict(maxfev=4000,xtol=1e-4,ftol=1e-10))
        if best is None or res.fun<best.fun: best=res
    z=np.sort(np.concatenate([zf,best.x])); s=stats(z,'adv_D%g'%D); s['zeros_window']=[float(v) for v in np.sort(best.x)]; return s
adv=[]
for D in [1.0,1.5,2.0,3.0]:
    for sd in range(2):
        s=adversary(D,sd); adv.append(s); print('adversary D=%.1f: D_real=%.2f lam_band=% .3e lam_full=%.2e min_pivot=% .3e'%(D,s['D'],s['lam_band'],s['lam_full'],s['min_pivot']),flush=True)
out['adversary']=adv

# cone test, scale-free: Q_lo(s) = t * D_s^{1/2} R* D_s^{1/2}, D_s = diag of the two interface wheels,
# R* = median normalised stationary interface (CUE). By monotonicity of the Schur complement the family of
# cones {Q >= Q_lo(s)} is p-step invariant on a window iff f^p(Q_lo(s)) >= Q_lo(s+p) with positive pivots.
def fp_ok(B,s0,p,t,R):
    def lo(s):
        dd=np.sqrt(np.array([B[s,s],B[s+1,s+1]])); return t*np.outer(dd,dd)*R
    Q=lo(s0)
    for k in range(s0+2,s0+2+p):
        Q,piv=step(Q,B[k-2][k],B[k-1][k],B[k][k])
        if piv<=0 or Q[0,0]<=0: return False
    return np.linalg.eigvalsh(Q-lo(s0+p))[0]>=0
Rs=[]
for _ in range(10):
    B=band(Wmat(cue())); Q=B[:2,:2]
    for k in range(2,NW):
        Q,_=step(Q,B[k-2][k],B[k-1][k],B[k][k])
        dd=np.sqrt([B[k-1,k-1],B[k,k]]); Rs.append(Q/np.outer(dd,dd))
Rstar=np.median(np.array(Rs),axis=0); out['Rstar']=Rstar.tolist(); print('R*',Rstar)
tgrid=np.linspace(0.01,1.0,100)
def window_ok(B,p):
    return np.array([[fp_ok(B,s0,p,t,Rstar) for t in tgrid] for s0 in range(5,NW-p-8)])
cone={}
fams={'cue':[cue() for _ in range(8)],'gram':[np.arange(-20,NW+20)+rng.uniform(0,1,NW+40) for _ in range(4)],
      'gap2':[make_gap(cue(),27.3,2) for _ in range(3)],'gap4':[make_gap(cue(),27.3,4) for _ in range(3)],
      'cluster3':[make_cluster(cue(),30.0,3) for _ in range(3)]}
for p in [1,2,3,4,6,8]:
    cone[p]={}
    for name,zl in fams.items():
        M=np.concatenate([window_ok(band(Wmat(z)),p) for z in zl])
        ok=M.all(axis=0); frac=M.mean(axis=0)
        cone[p][name]=dict(t_interval=[float(tgrid[ok].min()),float(tgrid[ok].max())] if ok.any() else None,
                           best_t=float(tgrid[frac.argmax()]),best_fraction_windows_ok=float(frac.max()))
    print('p=%d'%p,{k:(v['t_interval'],round(v['best_fraction_windows_ok'],4)) for k,v in cone[p].items()},flush=True)
out['cone_t_intervals']=cone
json.dump(out,open(os.path.join(here,'results_B.json'),'w'),indent=1)
