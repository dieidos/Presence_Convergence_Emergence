"""mu and S_W inferred together, with no posited constant: python3 fixpoint.py PHASES H theta_mode
Inputs, as letters: H (verified height, Platt-Trudgian), X (through the phase file), and Trudgian's bound
|S(T)| <= E(T) = a log T + b log log T + e (a, b, e: letters from the literature, values in TRUDGIAN).
- mu(sigma): the smallest margin such that theorem V holds for |c| <= H - mu and S <= sigma:
  R(mu, sigma) = sum_{j>=0} nu(H + j) e^{(1/4 + D(mu)^2 - (mu + j)^2)/sigma^2} < 1, with G = 4pi E(H)/log((H - G - 1)/2pi) (length in which a zero falls),
  D(mu) = G/2 if mu >= G/2, else G, and nu(t) = log((t+1)/2pi)/2pi + 2E(t+1) + 1 (zeros per interval of height 1).
- S_W(c): the smallest width at which the bracket of theorem W is positive at c, certified in balls (s0_tour).
- Fixed point: sigma_0 = S_W(H), mu_i = mu(sigma_i), sigma_{i+1} = S_W(H - mu_i), until stable; one certifies R(mu*, sigma*) < 1."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import numpy as np, math, json, sys
from common_tour import *
TRUDGIAN=dict(a='0.112',b='0.278',e='2.51')    # Trudgian 2014, theorem 1: letters from the literature
fn=sys.argv[1]; H=int(sys.argv[2]); mode=sys.argv[3]
A_,B_,E_=(arb(TRUDGIAN[k]) for k in 'abe')
def Ebound(T): T=arb(T); return A_*T.log()+B_*T.log().log()+E_
def nu(t): t=arb(t); return ((t+1)/(2*arb.pi())).log()/(2*arb.pi())+2*Ebound(t+1)+1
# G(T) = 4pi E(T)/log(T/2pi) decreases for T > 2pi: dG/dl is proportional to b - e - a log 2pi - b(log 2pi)/l - b log l < 0 (l = log T), since e > b.
# Far from H: D <= D_glob = max(gamma_1, half-gaps of the zeros below T_1, G(T_1)/2), zeros certified in balls (Arb), T_1 the point where
# Trudgian's bound on the gap starts to decrease (taken at the first zero beyond which G(T) is decreasing, checked below).
from flint import acb
def Gof(T): T=arb(T); return 4*arb.pi()*Ebound(T)/(T/(2*arb.pi())).log()
g1=acb.zeta_zero(1).imag
assert E_>B_                                          # e > b: G decreasing
T1=arb(7)
while not Gof(T1)/2<=g1: T1=T1*2                    # beyond T_1, D <= G(T_1)/2 <= gamma_1; below it, the zeros themselves
k=1; zs=[]
while True:
    z=acb.zeta_zero(k).imag; zs.append(z)
    if z>T1+Gof(T1): break
    k+=1
halfgaps=[(zs[i+1]-zs[i])/2 for i in range(len(zs)-1)]
D_glob=zs[0]
for g in halfgaps+[Gof(T1)/2]:
    if g>D_glob: D_glob=g
D_glob=arb(D_glob.upper())
def G_near(d1):
    """Length in which a zero falls, valid for every height T >= H - d_1 - G - 1 (G decreases in T beyond T_1): fixed point."""
    g=Gof(arb(H)-d1)
    while True:
        g2=Gof(arb(H)-d1-g-1)
        if float(g2.mid())==float(g.mid()): return arb(g2.upper())
        g=g2
def R(mu,sig,D=None,Gn=None,mirror=True):
    """Ratio (unverified zeros)/(nearest zero), including the mirror zeros of ordinate <= -H (at distance >= H)."""
    base=R1(mu,sig,D,Gn)
    if mirror: base=base+R1(arb(H),sig,D if D is not None else (Gn if Gn is not None else G),None)
    return base
def R1(mu,sig,D=None,Gn=None):
    mu=arb(mu); sig=arb(sig)
    if D is None: D=Gn/2 if (mu>=Gn/2) else Gn
    tot=arb(0); j=0
    while True:
        term=nu(H+j)*((arb(1)/4+D*D-(mu+j)**2)/(sig*sig)).exp(); tot+=term
        if j>2 and term<arb(E52)*tot: break        # stop: term below machine precision; the remainder is bounded below
        j+=1
    # remainder: nu(H+j') <= nu(H+j)(1+j'-j) and the exponents decrease by at least (2(mu+j)+1)/sigma^2 per step
    q=(-(2*(mu+j)+1)/(sig*sig)).exp()
    tot+=term*q*(2-q)/((1-q)**2)          # sum_{k>=1}(1+k)q^k = q(2-q)/(1-q)^2
    return tot
def smallest(f):
    lo,hi=0.0,1.0
    while not f(hi): hi*=2
    while True:
        m=(lo+hi)/2
        if m in (lo,hi): break
        if f(m): hi=m
        else: lo=m
    return hi
def mu_of(sig):
    d1=smallest(lambda d: R(d,sig,D_glob)<1)        # beyond H - d_1: D <= D_glob suffices
    Gn=G_near(d1)
    mu=smallest(lambda m: R(m,sig,None,Gn)<1)        # between H - d_1 and H - mu: D <= G/2 (or G)
    return mu,d1,Gn
import subprocess
def S_W(mu):
    out=subprocess.run([sys.executable,_os.path.join(_os.path.dirname(_os.path.abspath(__file__)),'s0_tour.py'),fn,str(H),repr(mu),mode],capture_output=True,text=True,check=True).stdout
    return json.load(open(f's0_{fn[:-4]}_{mode}.json'))
hist=[]
sw=S_W(0.0); sig=sw['S_W']; mu=None
for it in range(8):
    mu2,d1,Gn=mu_of(sig); hist.append(dict(sigma=sig,mu=mu2,d1=d1)); print(hist[-1],flush=True)
    if mu2==mu: break
    mu=mu2; sw=S_W(mu); sig=sw['S_W']
r=R(mu,sig,None,Gn); r1=R(d1,sig,D_glob)
assert H-d1-float(Gn.upper())-1>float(T1.mid())
out=dict(G=float(Gn.upper()),D_glob=float(D_glob.upper()),T1=float(T1.mid()),zeros_used=len(zs),d1=d1,R_far=str(r1),certified_far=bool(r1<1),mu_star=mu,S_W=sig,R=str(r),certified=bool(r<1),s0=sw,history=hist,trudgian=TRUDGIAN,H=H)
json.dump(out,open(f'fixpoint_{fn[:-4]}_{mode}.json','w'),indent=1); print(out)
