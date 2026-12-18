# Certificate of the wheels of the given file (385 for weil_blocks385.json), WITHOUT any assumption on the libm: log in balls (Arb) then rounded (u),
# exp and cos by rtrig (Taylor + Lagrange, errors bounded by the IEEE 754 rules alone),
# cross terms bounded in balls (Arb). Gamma term and integrals in balls, tail in closed form.
# Usage: python cert_rt2.py weil_blocks385.json   (writes cert_rt385.json next to this script)
import numpy as np, json, time, os
from flint import arb, acb, ctx
ctx.prec=96
import sys
HERE=os.path.dirname(os.path.abspath(__file__))
BF=sys.argv[1] if len(sys.argv)>1 else 'weil_blocks385.json'
d=json.load(open(os.path.join(HERE,BF))); S=d['S']; X=10**7; u=2.0**-53
t0=time.time()
def sieve(N):
    v=np.ones(N+1,bool); v[:2]=False
    for i in range(2,int(N**.5)+1):
        if v[i]: v[i*i::i]=False
    return np.nonzero(v)[0]
P=sieve(X); q=[];lp=[]
for p in P:
    w=int(p)
    lpa=float(arb(int(p)).log().mid())
    while w<=X: q.append(w); lp.append(lpa); w*=int(p)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # rtrig.py sits next to this script
from rtrig import rcos, rexp_neg, err_trig, err_weight
lp_keep=list(lp)
qi=[int(x) for x in q]; q=np.array(q,float)
LQ=np.array([float(arb(x).log().mid()) for x in qi])                 # log q in balls, rounded: relative error <= u
lp=np.empty(len(qi))
for i,(x,l0) in enumerate(zip(qi,lp_keep)):
    lp[i]=l0
ARG=(S*LQ)**2/4; WQ=lp/np.sqrt(q)*rexp_neg(ARG); n=len(q)
relL=u
relW=err_weight(float(ARG.max()))                                     # Lambda, sqrt, /, argument, exp, products
# tail of the primes, closed form: sum_{n>X} Lambda(n)phi(n) <= 1.04*[X phi(X) + int_X^inf phi],  phi(x)=x^{-1/2}e^{-S^2 log^2 x/4}
Sa=arb(S); lX=arb(X).log()
phiX=arb(X)**arb(-0.5)*(-(Sa*lX)**2/4).exp()
# int_X^inf phi = int_{log X}^inf e^{t/2 - S^2 t^2/4} dt = (sqrt(pi)/S) e^{1/(4S^2)} * erfc(S log X/2 - 1/(2S))
intphi=(arb.pi().sqrt()/Sa)*(1/(4*Sa*Sa)).exp()*((Sa*lX/2-1/(2*Sa)).erfc())
THETA=arb(4).log()*(1+arb(X).log()/arb(2).log()/arb(X).sqrt())   # theta_X computed (Erdos), no constant
TAIL=THETA*(arb(X)*phiX+intphi)
g0f=Sa/(2*arb.pi().sqrt())
def arch_ball(m):
    # (1/2pi) int e^{-((r-m)/S)^2} Re psi(1/4+ir/2) dr, on [m-10S, m+10S] in balls + bounded tail
    mm=m if isinstance(m,arb) else arb(m)
    f=lambda z,an: (-( (z-mm)/Sa)**2).exp()*((acb(0.25)+acb(0,0.5)*z).digamma()+(acb(0.25)-acb(0,0.5)*z).digamma())/2
    I=acb.integral(f,mm-10*Sa,mm+10*Sa,rel_tol=2.0**-60)
    # tail: |psi(1/4+ir/2)| <= log(2+|r|)+7 (Binet + recurrence); int_{|r-m|>10S} e^{-((r-m)/S)^2}(log(2+|r|)+7) dr
    tail=arb(S)*arb.pi().sqrt()*(arb(-100).exp())*((2+abs(mm)+20*Sa).log()+8)
    return arb(I.real.mid(), I.real.rad()+tail.upper())/(2*arb.pi())
def pair_ball(a,b):
    A=(-(arb(a)-arb(b))**2/(4*Sa*Sa)).exp(); mb=(arb(a)+arb(b))/2; m=float(mb.mid())
    dm=float((abs(mb-arb(m))).upper())*(1+1e-9)    # gap between the exact midpoint and the double m
    hpi=2*((-((acb(0,0.5)-acb(mb))/acb(Sa))**2).exp()).real
    ar=arch_ball(mb)
    x=m*LQ; EC,_=err_trig(float(np.abs(x).max())*(1+4*u)+1)
    prim_f=float(np.sum(WQ*rcos(np.abs(x))))
    e_terms=(float(np.sum(WQ*relW))+float(np.sum(WQ*(abs(m)*LQ*(relL+u)+EC+dm*LQ*(1+4*u)))))*(1+1e-9)
    e_sum=(n-1)*u*float(np.sum(WQ))*1.01
    prim=arb(prim_f, e_terms+e_sum)+arb(0,1)*TAIL     # the tail added as a ball centred at 0
    return A*(hpi+ar)-A*g0f*arb.pi().log()-2*A*g0f*prim
def mirror_bound(a,b):
    # pairs (a,-b) and (-a,b): factor e^{-(a+b)^2/4S^2}; |bracket| <= 2e^{1/4S^2} (poles) + |arch| + (S/2sqrt(pi))(log pi + 2 sum WQ + 2 TAIL)
    A=(-(arb(a)+arb(b))**2/(4*Sa*Sa)).exp()
    br=2*(1/(4*Sa*Sa)).exp()+5+(2+abs(arb(a)-arb(b))/2).log()+g0f*(arb.pi().log()+2*arb(float(WQ.sum())*1.01)+2*TAIL)
    return 2*A*br
def window(C):
    k=len(C); M=[[None]*k for _ in range(k)]
    for i in range(k):
        for j in range(i,k):
            v=2*pair_ball(C[i],C[j])                # (a,b) and (-a,-b): equal
            mb=mirror_bound(C[i],C[j])
            v=arb(v.mid(),v.rad()+mb.upper())
            M[i][j]=M[j][i]=v
    return M
def chol_ok(M,mu):
    k=len(M); L=[[arb(0)]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1):
            s_=M[i][j]-(arb(mu) if i==j else arb(0))
            for t in range(j): s_-=L[i][t]*L[j][t]
            if i==j:
                if not s_>0: return False
                L[i][i]=s_.sqrt()
            else: L[i][j]=s_/L[j][j]
    return True
res=[];mus=[]
for w in d['windows']:
    C=w['centres']; M=window(C); lam=float(np.linalg.eigvalsh(np.array([[float(x.mid()) for x in row] for row in M]))[0])
    lo,hi=0.0,lam
    for _ in range(26):
        mid=(lo+hi)/2
        if chol_ok(M,mid): lo=mid
        else: hi=mid
    rads=max(float(M[i][j].rad()) for i in range(len(C)) for j in range(len(C)))
    res.append(dict(window=w['window'],wheels=len(C),mu_proved=lo,max_radius=rads)); mus.append(lo); print(res[-1],flush=True)
# cross terms in balls (same bound as cert.py, Trudgian density), density factor 2 corrected
def nz(T):
    T=arb(T); assert T>10; return (T/(2*arb.pi())).log()/(2*arb.pi())+1+2*(arb('0.112')*(T+1).log()+arb('0.278')*(T+1).log().log()+arb('2.51'))
def cb(Ci,Cj):
    tot=arb(0)
    for a in Ci:
        row=arb(0)
        for b in Cj:
            dd=abs(arb(a)-arb(b)); mm=(arb(a)+arb(b))/2
            dens=nz(mm+5)*(1+2*sum((-(arb(k*k))/(Sa*Sa)).exp() for k in range(1,20))+2*(-(arb(400))/(Sa*Sa)).exp()/(1-(-(arb(41))/(Sa*Sa)).exp()))
            row+=4*(1/(4*Sa*Sa)).exp()*(-(dd*dd)/(4*Sa*Sa)).exp()*dens
        if row.upper()>tot.upper(): tot=arb(row.upper())
    return tot
blocks=[w['centres'] for w in d['windows']]
cross=[[arb(0) if i==j else arb((2*(cb(blocks[i],blocks[j])*cb(blocks[j],blocks[i])).sqrt()).upper()) for j in range(20)] for i in range(20)]
# last aggregation in balls, with no return to floats; glob is rounded down
marges=[arb(mus[i])-sum(cross[i],arb(0)) for i in range(len(mus))]
assert all(x>0 for x in marges)
glob=min(float(x.lower()) for x in marges)
glob=__import__('math').nextafter(glob,-__import__('math').inf)
json.dump(dict(S=S,X=X,wheels=sum(r['wheels'] for r in res),windows=res,proved_global_margin=glob,assumption="none on the libm: log in balls, exp and cos by rtrig (IEEE 754), cross blocks in balls",seconds=round(time.time()-t0)),open(os.path.join(HERE,BF.replace('weil_blocks','cert_rt')),'w'),indent=1)
print("proved global margin",glob,round(time.time()-t0),"s")
