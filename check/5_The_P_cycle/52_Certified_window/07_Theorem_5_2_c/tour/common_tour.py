"""What each tour computes instead of positing it. Inputs: the question (H, L), the phase file (X), and the declared
assumption nu on numpy (cos, sin, exp exact within nu ulp). Everything else is computed here."""
import numpy as np, math
from flint import arb, acb, ctx
ctx.prec=128
E52=2.0**-52; E53=2.0**-53

def theta(X0, mode):
    """theta such that psi(x) <= theta*x for all x >= X0.
    'E': computed. vartheta(x) <= x log 4 (the product of the primes <= x divides C(2m+1, m) <= 4^m, Erdos), and
          psi(x) = sum_{k <= log2 x} vartheta(x^{1/k}) <= log 4 * (x + sqrt(x) * log2 x); log2 x/sqrt(x) decreases for x >= e^2.
    'RS': the constant 1.03883 of Rosser-Schoenfeld (1962), an input from the literature."""
    if mode=='RS': return arb('1.03883')
    x=arb(X0); return arb(4).log()*(1+x.log()/arb(2).log()/x.sqrt())

def a_psi():
    """max |Re psi(1/4 + iy)| on [0, 1], in balls (2000 balls)."""
    m=arb(0)
    for k in range(2000):
        v=abs(acb(arb('0.25'),arb((2*k+1)/4000,1/4000)).digamma().real)
        if v.upper()>m.upper(): m=arb(v.upper())
    return m

def eps_kappa(kappa, S, cmax, apsi):
    """Loss outside the window |r - c| < kappa*S, normalised: |Re psi(1/4+iy)| <= max(a_psi, log(1+y) + 1) (Binet for y >= 1),
    log(1 + c + S|u|) <= log(2+c) + S|u|; mass erfc(kappa), first moment e^{-kappa^2}/sqrt(pi)."""
    k=arb(kappa); return k.erfc()*(apsi+3+2*(2+arb(cmax)+k*arb(S)).log())+arb(S)*(-(k*k)).exp()/arb.pi().sqrt()

def kappa_for(S, cmax, apsi, A0):
    """The smallest integer kappa whose loss is below machine precision relative to the density A0."""
    k=1
    while not (eps_kappa(k,S,cmax,apsi)<arb(E52)*A0): k+=1
    return k

def tails(S, X0, psiX_low, th, kmax=2):
    """sum_{n > X0} Lambda(n) n^{-1/2} e^{-S^2 log^2 n/4} log^k n <= -psi(X0) f_k(X0) + theta(X0 f_k(X0) + int_{log X0}^inf e^{u/2 - S^2u^2/4} u^k du),
    by summation by parts (f_k decreases beyond X0 since k/log X0 < 1/2); integrals in closed form, in balls."""
    S=arb(S); LX=arb(X0).log(); assert kmax/float(LX.mid())<0.5
    al=S*S/4; u0=1/(S*S); b=LX-u0; Ex=(1/(4*S*S)).exp(); g=(-al*b*b).exp()
    I0=(arb.pi()/al).sqrt()/2*(al.sqrt()*b).erfc(); J1=g/(2*al); J2=b*g/(2*al)+I0/(2*al)
    I=[Ex*I0, Ex*(J1+u0*I0), Ex*(J2+2*u0*J1+u0*u0*I0)]
    out=[]
    for k in range(kmax+1):
        f=arb(X0).rsqrt()*(-(al*LX*LX)).exp()*LX**k
        out.append(math.nextafter(float((-arb(psiX_low)*f+th*(arb(X0)*f+I[k])).upper()),math.inf))
    return out
