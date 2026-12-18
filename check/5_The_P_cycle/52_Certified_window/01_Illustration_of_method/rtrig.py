"""Certified cos, sin, exp in double precision: no assumption on the libm.
Only admitted rules: IEEE 754 (+, -, *, /, sqrt rounded to nearest, unit u = 2^-53) and Taylor's formula with Lagrange remainder.
Each function returns the value; err_* returns a bound on the absolute error (cos, sin) or relative error (exp), computed in balls."""
import numpy as np, math
from flint import arb, ctx
ctx.prec=128
u=2.0**-53
def gamma(m): return m*u/(1-m*u)
def up(x): return math.nextafter(float(x.upper()),math.inf)   # outward rounding: float(.) alone may round down

# 2*pi and ln 2 split: C1 has 30 significant bits (k*C1 exact for |k| < 2^22), C2 = fl(c - C1); delta = |c - C1 - C2| in balls
def split(c):
    m,e=math.frexp(float(c.mid())); C1=math.ldexp(math.floor(m*2**30),e-30); C2=float((c-arb(C1)).mid())
    d=abs(c-arb(C1)-arb(C2)); return C1,C2,up(d)
TP1,TP2,TPd=split(2*arb.pi()); L21,L22,L2d=split(arb(2).log())
NC=15   # degree: cos up to r^{2NC}, sin up to r^{2NC+1}
CC=np.array([(-1)**i/math.factorial(2*i) for i in range(NC+1)])
SC=np.array([(-1)**i/math.factorial(2*i+1) for i in range(NC+1)])
NE=22
EC=np.array([(-1)**i/math.factorial(i) for i in range(NE+1)])

def reduce2pi(x):
    k=np.rint(x*(1/TP1)); r=(x-k*TP1)-k*TP2; return r,k
def horner(c,y):
    p=np.full_like(y,c[-1])
    for a in c[-2::-1]: p=p*y+a
    return p
def rcos(x):
    r,_=reduce2pi(x); return horner(CC,r*r)
def rsin(x):
    r,_=reduce2pi(x); return r*horner(SC,r*r)
def rexp_neg(z):
    """e^{-z}, z >= 0: z = j ln2 + r, r in [0, ln2), e^{-z} = 2^{-j} e^{-r}."""
    j=np.floor(z*(1/L21)); r=(z-j*L21)-j*L22; return np.ldexp(horner(EC,r),-j.astype(np.int64))

def err_trig(xmax):
    """Uniform bound on |rcos(x) - cos x| and |rsin(x) - sin x| for 0 <= x <= xmax (x exact in double)."""
    kmax=math.ceil(xmax/TP1)+1; assert kmax<2**22
    dr=arb(kmax)*arb(TPd)+arb(u)*(arb(kmax)*abs(arb(TP2))+arb(4))     # delta*k + roundings of k*C2 and of the subtraction (Sterbenz: x - k*C1 exact)
    # k = rint(fl(x*fl(1/C1))): |x/C1 - k| <= 1/2 + rho, rho = (2u + u)*xmax/C1; hence |r| <= C1(1/2 + rho) + k|C2| + dr
    rho=arb(3*u)*arb(xmax)/arb(TP1)+arb(u)
    R=arb(TP1)*(arb(1)/2+rho)+arb(kmax)*abs(arb(TP2))+dr
    m=2*NC+4; g=arb(gamma(m))
    lag_c=R**(2*NC+2)/arb(math.factorial(2*NC+2)); lag_s=R**(2*NC+3)/arb(math.factorial(2*NC+3))
    ec=g*(R.cosh()+R*R.sinh())+lag_c+dr                                  # Horner (rounded coefficients and r^2 included) + Lagrange + |cos'| <= 1 times the error on r
    es=g*(R.sinh()+R*R.cosh())*2+lag_s+dr
    return up(ec),up(es)
def err_weight(zmax):
    """Relative error of w = Lambda/sqrt(n) * e^{-(S log n)^2/4} computed in double: Lambda, log n rounded (u each), sqrt and / (u each),
    z = (S*L)^2/4 within gamma_4 relative, hence e^{-z} within e^{gamma_4 z} - 1, then rexp and the product."""
    z=arb(zmax)*(1+arb(gamma(5)))
    e=(1+arb(gamma(4)))*(arb(gamma(5))*z).exp()*(1+arb(err_exp(up(z))))-1
    return up(e)
def err_exp(zmax):
    """Horner: Higham termwise bound sum gamma_{2i+1}|a_i|R^i <= gamma_{2n+1} sum|a_i|R^i (n = NE); bound on |rexp_neg(z)/e^{-z} - 1| for 0 <= z <= zmax (z exact in double)."""
    jmax=math.ceil(zmax/L21)+1
    dr=arb(jmax)*arb(L2d)+arb(u)*(arb(jmax)*abs(arb(L22))+arb(2))        # error on r
    rho=arb(3*u)*arb(zmax)/arb(L21)+arb(u)
    R=arb(L21)*(1+rho)+arb(jmax)*abs(arb(L22))+dr; g=arb(gamma(NE+3))   # floor: r in [-rho*C1, C1(1+rho)]; |r| <= R
    lag=R**(NE+1)/arb(math.factorial(NE+1))
    e=((g*R.exp()+lag)*R.exp()+1)*dr.exp()-1                          # e^{-r} >= e^{-R}: relative <= e^{R} * absolute; sum|a_i|r^i = e^r
    return up(e)
if __name__=="__main__":
    # check (not a source of any constant): comparison with Arb at random points
    rng=np.random.default_rng(1); x=rng.uniform(0,220,2000); z=rng.uniform(0,40,2000)
    ec,es=err_trig(220); ee=err_exp(40)
    mc=max(abs(float((arb(float(a)).cos()-arb(float(b))).mid())) for a,b in zip(x,rcos(x)))
    ms=max(abs(float((arb(float(a)).sin()-arb(float(b))).mid())) for a,b in zip(x,rsin(x)))
    me=max(abs(float(((arb(float(b))/(-arb(float(a))).exp())-1).mid())) for a,b in zip(z,rexp_neg(z)))
    print("cos bound",ec,"observed",mc); print("sin bound",es,"observed",ms); print("exp rel bound",ee,"observed",me)
    assert mc<=ec and ms<=es and me<=ee
    # IEEE 754 binary64 without FMA contraction for the elementwise a*b+c of NumPy (CPython floats never contract)
    p,q,c=rng.uniform(-1,1,20000),rng.uniform(0,40,20000),rng.uniform(-1,1,20000)
    assert (p*q+c).tolist()==[a*b+d for a,b,d in zip(p.tolist(),q.tolist(),c.tolist())]
    print("elementwise a*b+c: two roundings, no FMA contraction")
