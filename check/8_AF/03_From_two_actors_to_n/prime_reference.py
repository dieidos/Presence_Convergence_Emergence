"""Finite prime-side comparison, nonsymmetrized Gaussian translates. See report."""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # sibling modules, also under python -I
import argparse, hashlib, json, math, time
import flint
from pathlib import Path
from flint import arb, acb, ctx
from alicia_balls import ldl, show

def preconditioner(M):
    n=len(M)
    B=[[z.mid() for z in row] for row in M]
    L=[[arb(int(i==j)) for j in range(n)] for i in range(n)]
    D=[]
    for k in range(n):
        d=B[k][k]
        if not d>0: return None
        D.append(d)
        for i in range(k+1,n): L[i][k]=(B[i][k]/d).mid()
        for i in range(k+1,n):
            for j in range(i,n):
                B[i][j]=(B[i][j]-L[i][k]*L[j][k]*d).mid()
                B[j][i]=B[i][j]
    T=[[arb(int(i==j)) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i):
            T[i][j]=(-sum((L[i][k]*T[k][j] for k in range(j,i)),arb(0))).mid()
    T=[[(z/D[i].sqrt()).mid() for z in row] for i,row in enumerate(T)]
    assert all(T[i][i]>0 for i in range(n))
    return T

def certify(M,T):
    basic=ldl(M)
    if basic['status']=='positive_definite' or T is None: return basic
    n=len(M)
    TM=[[sum((T[i][k]*M[k][j] for k in range(n)),arb(0)) for j in range(n)] for i in range(n)]
    C=[[sum((TM[i][k]*T[j][k] for k in range(n)),arb(0)) for j in range(n)] for i in range(n)]
    margins=[C[i][i]-sum((abs(C[i][j]) for j in range(n) if i!=j),arb(0)) for i in range(n)]
    if all(z>0 for z in margins):
        return dict(status='positive_definite',method='congruence_Gershgorin',margins=[show(z) for z in margins])
    return basic

parser = argparse.ArgumentParser()
parser.add_argument('--cutoff', type=int, default=1000000)
parser.add_argument('--bits', type=int, default=256)
args = parser.parse_args()
ctx.prec = args.bits
S = arb('1.2')
X = args.cutoff
x = arb('9878.218713195596715481518238918202175610')
cs = [x+arb(k)/5 for k in range(-7,8)]
t0 = time.time()
sieve = bytearray(b'\1')*(X+1)
sieve[:2] = b'\0\0'
for p in range(2, math.isqrt(X)+1):
    if sieve[p]: sieve[p*p::p] = b'\0'*((X-p*p)//p+1)
ps = [p for p in range(2,X+1) if sieve[p]]
sums = [arb(0) for _ in range(29)]
ref = [arb(0) for _ in range(15)]
count = 0
for p in ps:
    lp = arb(p).log()
    n = p
    while n <= X:
        l = arb(n).log()
        w = lp/arb(n).sqrt()*(-S*S*l*l/4).exp()
        step = (l/10).cos()
        a = ((x-arb(14)/10)*l).cos()
        b = ((x-arb(13)/10)*l).cos()
        sums[0] += w*a
        sums[1] += w*b
        for k in range(2,29):
            a,b = b,2*step*b-a
            sums[k] += w*b
        step = (l/5).cos()
        a,b = arb(1),step
        ref[0] += w
        ref[1] += w*b
        for k in range(2,15):
            a,b = b,2*step*b-a
            ref[k] += w*b
        count += 1
        n *= p
print('prime sums',count,'seconds',time.time()-t0,flush=True)

# Elementary von Mangoldt bound Lambda(n)<=log(n), no PNT or zero input.
# Decreasing f(t)=log(t)/sqrt(t)*exp(-S²log²(t)/4) for t>=X.
# sum(n>X) f(n) <= integral_X^infty f(t)dt.
# u=log(t), v=u-1/S² gives a closed Gaussian integral.
u = arb(X).log()
v = u-1/(S*S)
assert 1/u-arb(1)/2-S*S*u/2 < 0
tail = (1/(4*S*S)).exp()*(2/(S*S)*(-S*S*v*v/4).exp()
       +arb.pi().sqrt()/(S*S*S)*(S*v/2).erfc())
g0 = S/(2*arb.pi().sqrt())
ks = []
for k in range(29):
    m = x+arb(k-14)/10
    def integrand(z, analytic):
        r = m+S*z
        return (-z*z).exp()*((acb(arb(1)/4)+acb(0,arb(1)/2)*r).digamma()
               +(acb(arb(1)/4)-acb(0,arb(1)/2)*r).digamma())/2
    integral = S*acb.integral(integrand,-20,20,rel_tol=arb(2)**-180).real/(2*arb.pi())
    # Standard digamma bound |Re psi(1/4+ir/2)|<=log(2+|r|)+7.
    arch_tail = S*arb.pi().sqrt()*arb(-400).exp()*((2+abs(m)+40*S).log()+8)/(2*arb.pi())
    z = (acb(0,arb(1)/2)-m)/S
    poles = 2*(-z*z).exp().real
    ks.append(poles+integral-g0*arb.pi().log()-2*g0*sums[k]
              +arb(0,(2*g0*tail+arch_tail).upper()))
print('integrals seconds',time.time()-t0,'entry tail',show(2*g0*tail),flush=True)
W = [[(-((arb(i-j)/5)**2)/(4*S*S)).exp()*ks[i+j] for j in range(15)] for i in range(15)]
R = [[ref[abs(i-j)]/ref[0] for j in range(15)] for i in range(15)]
cases = []
for n in (1,3,5,7,9,11,13,15):
    off = (15-n)//2
    w = [row[off:off+n] for row in W[off:off+n]]
    r = [row[off:off+n] for row in R[off:off+n]]
    T=preconditioner(w)
    cw, cr = certify(w,T), ldl(r)
    result = dict(n=n,W=cw,R=cr)
    if cw['status']==cr['status']=='positive_definite':
        for exponent in range(0,201):
            mu = arb(2)**(-exponent)
            check = certify([[w[i][j]-mu*r[i][j] for j in range(n)] for i in range(n)],T)
            if check['status']=='positive_definite':
                result.update(mu_power=-exponent,comparison=check)
                break
    cases.append(result)
    print('n',n,'W',cw['status'],'R',cr['status'],'mu',result.get('mu_power'),flush=True)
out = dict(bits=ctx.prec,flint=flint.__version__,
           script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           S=show(S),X=X,centre=show(x),prime_powers=count,
           prime_tail=show(tail),entry_tail=show(2*g0*tail),seconds=time.time()-t0,
           W=[[z.str(75) for z in row] for row in W],
           R=[[z.str(75) for z in row] for row in R],cases=cases)
Path(__file__).with_name(f'prime_reference_{X}_{ctx.prec}.json').write_text(json.dumps(out,indent=2),encoding='utf8')
