"""Closed-form law: T_X(S) = (th-1) e^{L/2-S^2L^2/4} + th e^{1/4S^2} (sqrt(pi)/S) erfc(S(L-1/S^2)/2)  (psi(X)=X),
S*(X): root of T_X(S) = Abar := (A-2 maxP)/2.  Expansion: S*^2 = 2/L - 4 log(Abar/C)/L^2 + ..., C=(th-1)+th/(S^2L/2-1/2).
Path: L = log X needed for target S, for a range of Abar.  Cost from the measured chain."""
import os
import json, math, glob, mpmath as mp
F=os.path.dirname(os.path.abspath(__file__))+os.sep
th=lambda X: math.log(4)*(1+math.log2(X)/math.sqrt(X))
def T(S,L,t):
    S=mp.mpf(S); L=mp.mpf(L)
    return (t-1)*mp.e**(L/2-S*S*L*L/4)+t*mp.e**(1/(4*S*S))*mp.sqrt(mp.pi)/S*mp.erfc(S*(L-1/(S*S))/2)
res={}
for f in sorted(glob.glob(F+'law_sx_*.json')): res.update(json.load(open(f)))
print("X | sampled root (E) | closed-form root with sampled Abar | 1st-order expansion | sqrt(2/logX) | root RS")
for X in sorted(res,key=int):
    r=res[X]; X=int(X); L=math.log(X); t=th(X); S0=r['root_E']
    if S0 is None: continue
    row=min(r['rows'],key=lambda q:abs(q['S']-S0)); Ab=(row['A']-2*row['maxP'])/2
    Sc=float(mp.findroot(lambda s: T(s,L,t)-Ab,S0))
    C=(t-1)+t/(S0*S0*L/2-0.5); Se=math.sqrt(2/L-4*math.log(Ab/C)/L**2)
    print(f"{X:.0e} | {S0:.5f} | {Sc:.5f} (Abar={Ab:.2f}, maxP={row['maxP']:.2f}) | {Se:.5f} | {math.sqrt(2/L):.5f} | {r['root_RS']:.5f}")
cost_tp=650/(1300*5762859)   # s per term per t-point, certified chain, last links at X=1e8
print("cost per term-point",cost_tp)
for S in (0.3,0.25,0.2,0.15,0.1):
    for Ab in (0.05,1.0,8.0):
        t=math.log(4); L=float(mp.findroot(lambda l: T(S,l,t)-Ab, 2/S**2))
        X=mp.e**L; terms=X/L
        yrs=float(terms*1300*cost_tp/3.15e7)
        print(f"S={S} Abar={Ab}: log X={L:.1f} (2/S^2={2/S**2:.1f}), X=10^{L/math.log(10):.1f}, terms~10^{float(mp.log10(terms)):.1f}, one width ~{yrs:.2e} core-years")
    tR=1.03883; L=float(mp.findroot(lambda l: T(S,l,tR)-1.0, 2/S**2)); print(f"   RS theta, Abar=1: log X={L:.1f}")
