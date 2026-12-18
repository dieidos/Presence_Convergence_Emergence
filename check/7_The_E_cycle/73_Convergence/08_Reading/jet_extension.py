"""Prime-side first jets and rigorous third-derivative remainder bounds."""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # sibling modules, also under python -I
from pathlib import Path
import sys,json,hashlib
from flint import arb,acb,arb_mat,ctx
import arithmetic_extension as base
ctx.prec=256; base.ctx.prec=256; base.X=200000
s=arb('1.5'); L=12; g=s/(2*arb.pi().sqrt())
data=base.prime_data()

def moments(y,b,degree):
    l=arb(y).log(); b=arb(b);e=(b*l-s*s*l*l/4).exp()
    out=[arb.pi().sqrt()/s*(b*b/(s*s)).exp()*(s*l/2-b/s).erfc()]
    for k in range(1,degree+1):
        out.append(2*l**(k-1)*e/(s*s)+2*b*out[k-1]/(s*s)+(2*(k-1)*out[k-2]/(s*s) if k>1 else 0))
    return out

tail=moments(base.X,'.5',3)
assert 3/arb(base.X).log()-arb('.5')-s*s*arb(base.X).log()/2<0
cache={}
def K(m):
    m=arb(m);key=str(m)
    if key in cache:return cache[key]
    H=[arb.pi().sqrt()*arb(L).erfc(),arb(-L*L).exp()]
    H.append(arb(L)*H[1]+H[0]/2);H.append((L*L+1)*H[1])
    tails=[s*(6+abs(m))*H[0]+s*s*H[1],
           2*((6+abs(m))*H[1]+s*H[2]),
           4*(6+abs(m))/s*H[2]+4*H[3]+2*(6+abs(m))/s*H[0]+2*H[1]]
    arch=[]
    for j in range(3):
        def integrand(z,analytic):
            u=z-m
            poly=[acb(1),2*u/(s*s),4*u*u/s**4-2/(s*s)][j]
            return poly*(-(u/s)**2).exp()*((acb('.25')+acb(0,'.5')*z).digamma()+(acb('.25')-acb(0,'.5')*z).digamma())/2
        v=acb.integral(integrand,m-L*s,m+L*s,rel_tol=2.0**-160,abs_tol=2.0**-160)
        arch.append((v.real+arb(0,tails[j].upper()))/(2*arb.pi()))
    z=acb(0,'.5')-m; p=(-(z/s)**2).exp()
    poles=[2*p.real,2*(2*z/(s*s)*p).real,2*((4*z*z/s**4-2/(s*s))*p).real]
    sums=[arb(0),arb(0),arb(0)]
    for u,w in data:
        co=(m*u).cos();si=(m*u).sin()
        sums[0]+=w*co;sums[1]-=w*u*si;sums[2]-=w*u*u*co
    vals=[poles[j]+arch[j]-2*g*(sums[j]+arb(0,tail[j+1].upper()))-(g*arb.pi().log() if j==0 else 0) for j in range(3)]
    cache[key]=vals
    print('kernel jet at',key,flush=True)
    return vals

def pair(a,b):
    a,b=arb(a),arb(b);d=a-b;w=(-(d*d)/(4*s*s)).exp();k=K((a+b)/2)
    return (w*k[0],w*(d/(2*s*s)*k[0]+k[1]/2),
            w*((1/(2*s*s)-d*d/(4*s**4))*k[0]+k[2]/4))

source=Path(__file__).with_name('arithmetic_extension.json');raw=json.loads(source.read_text())
idx=[0,2];centres=[14,21]
A=arb_mat([[arb(raw['matrix'][i][j])for j in idx]for i in idx])
assert A[0,0]>0 and A.det()>0
Ai=A.inv()
frob=lambda M:sum((M[i,j]**2 for i in range(M.nrows())for j in range(M.ncols())),arb(0)).sqrt()
amin=1/frob(Ai)
# Cauchy bound on complex centre discs of radius one, real parts <=23.
C=arb(23);Y=16
assert 1/arb(Y).log()+arb('.5')-s*s*arb(Y).log()/2<0
V=sum((arb(n).log()*arb(n).sqrt()*(-s*s*arb(n).log()**2/4).exp()for n in range(2,Y+1)),arb(0))+moments(Y,'1.5',1)[1]
ex=(1/(s*s)).exp()
M=8*(arb('2.25')/(s*s)).exp()+4*ex*(g*(6+C)+s*s/(2*arb.pi()))+4*g*ex*arb.pi().log()+8*g*ex*V
third=24*M+24*len(centres)*M*M/amin
records=[]
for a in centres:
    q=[]
    for u in centres:
        plus=pair(u,a);minus=pair(u,-a)
        q.append([2*(plus[1]-minus[1])])
        # Independent value agrees with previous arithmetic enclosure.
        old=A[centres.index(u),centres.index(a)]
        assert (2*(plus[0]+minus[0])-old).contains(0)
    B=arb_mat(q)
    D=2*(pair(a,a)[2]-pair(a,-a)[2])
    J=D-(B.transpose()*Ai*B)[0,0]
    assert J>0
    j=arb(J.lower());radius=arb((3*j/third).lower())
    assert radius>0 and radius<1
    coefficient=J-third*radius/6
    assert coefficient>0
    records.append(dict(centre=a,cross_jet=[str(v[0])for v in q],jet_diagonal=str(D),
                        residual_jet=str(J),radius=str(radius),quadratic_lower_coefficient=str(coefficient)))
    print('JET CERTIFIED',records[-1],flush=True)
out=dict(bits=ctx.prec,X=base.X,S=str(s),seed=centres,source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
         source=source.name,prime_tail_moments=list(map(str,tail[1:])),complex_kernel_bound=str(M),
         schur_third_derivative_bound=str(third),records=records,
         scope='First jets and Taylor remainders; each new centre separately; no higher-jet or RH claim')
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
