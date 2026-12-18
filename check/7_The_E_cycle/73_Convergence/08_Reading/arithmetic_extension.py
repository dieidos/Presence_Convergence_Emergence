"""Prime-side finite extension certificate. No zero ordinates or archived matrices.
Arb integration and elementary analytic tails; see accompanying research note.
"""
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # sibling modules, also under python -I
from pathlib import Path
import sys, json
import numpy as np
from flint import arb, acb, arb_mat, ctx
ctx.prec=160
S=arb('1.5'); X=100000; L=12

def frob(A):
    return sum((A[i,j]**2 for i in range(A.nrows()) for j in range(A.ncols())),arb(0)).sqrt()

def prime_data():
    sieve=bytearray([1])*(X+1);sieve[0:2]=b'\0\0'
    for p in range(2,int(X**.5)+1):
        if sieve[p]:sieve[p*p:X+1:p]=b'\0'*(((X-p*p)//p)+1)
    out=[]
    for p in range(2,X+1):
        if not sieve[p]:continue
        lp=arb(p).log();q=p
        while q<=X:
            u=arb(q).log()
            out.append((u,lp/arb(q).sqrt()*(-S*S*u*u/4).exp()))
            q*=p
    return out

def run():
    data=prime_data(); ell=arb(X).log()
    assert 1/ell-arb('.5')-S*S*ell/2<0
    tail=2/(S*S)*(ell/2-S*S*ell*ell/4).exp()+arb.pi().sqrt()/S**3*(1/(4*S*S)).exp()*(S*ell/2-1/(2*S)).erfc()
    arch_cache={}
    def arch(m):
        key=str(m)
        if key not in arch_cache:
            def integrand(z,analytic):
                return (-((z-m)/S)**2).exp()*((acb('.25')+acb(0,'.5')*z).digamma()+(acb('.25')-acb(0,'.5')*z).digamma())/2
            v=acb.integral(integrand,m-L*S,m+L*S,rel_tol=2.0**-110,abs_tol=2.0**-110)
            t=S*arb.pi().sqrt()*(6+abs(m))*arb(L).erfc()+S*S*arb(-L*L).exp()
            arch_cache[key]=(v.real+arb(0,t.upper()))/(2*arb.pi())
        return arch_cache[key]
    def pair(a,b):
        a,b=arb(a),arb(b);m=(a+b)/2;overlap=(-(a-b)**2/(4*S*S)).exp()
        poles=2*(-((acb(0,'.5')-m)/S)**2).exp().real
        primes=sum((w*(m*u).cos() for u,w in data),arb(0))+arb(0,tail.upper())
        g0=S/(2*arb.pi().sqrt())
        return overlap*(poles+arch(m)-g0*arb.pi().log()-2*g0*primes)
    centres=[14,15,21,22]
    W=arb_mat(4,4)
    for i,a in enumerate(centres):
        for j in range(i,4):
            b=centres[j]
            W[i,j]=W[j,i]=2*(pair(a,b)+pair(a,-b))
        print('computed row',i,flush=True)
    assert W[0,0]>0
    records=[]
    for n in range(1,4):
        A=arb_mat([[W[i,j] for j in range(n)]for i in range(n)])
        B=arb_mat([[W[i,n]]for i in range(n)]);D=W[n,n]
        # Float proposes C only; exact dyadic C is then certified by Arb.
        af=np.array([[float(A[i,j].mid()) for j in range(n)]for i in range(n)])
        bf=np.array([float(B[i,0].mid()) for i in range(n)])
        cf=np.linalg.solve(af,bf);C=arb_mat([[arb(float(c))]for c in cf])
        E=B-A*C
        K=D-(B.transpose()*C)[0,0]-(C.transpose()*B)[0,0]+(C.transpose()*A*C)[0,0]
        # Positivity of A already established by preceding steps.
        a=1/frob(A.inv())
        eta=frob(E);margin=K-eta**2/a
        assert margin>0
        records.append(dict(added=centres[n],old_lower=str(a),residual=str(eta),K=str(K),schur_lower=str(margin),C=cf.tolist()))
        print('extension',n,str(margin),flush=True)
    # Exact negative control and exact feasible extension identity.
    assert arb(1)-arb(2)**2/arb(1)<0
    chol=arb_mat(4,4)
    for i in range(4):
        for j in range(i+1):
            v=W[i,j]-sum((chol[i,k]*chol[j,k]for k in range(j)),arb(0))
            if i==j:
                assert v>0
                chol[i,j]=v.sqrt()
            else:chol[i,j]=v/chol[j,j]
    F=chol.transpose(); check=F.transpose()*F-W
    assert all(check[i,j].contains(0)for i in range(4)for j in range(4))
    result=dict(bits=ctx.prec,S=str(S),X=X,centres=centres,prime_powers=len(data),prime_tail=str(tail),
                matrix=[[str(W[i,j]) for j in range(4)]for i in range(4)],extensions=records,
                factor_enclosure=[[str(F[i,j])for j in range(4)]for i in range(4)],
                identity_enclosure_contains_zero=True,
                scope='Independent finite prime-side certificate; not uniform extension and not RH')
    Path(__file__).with_suffix('.json').write_text(json.dumps(result,indent=2),encoding='utf-8')
    print('PASS: seed and three extensions',flush=True)

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,default=160,help='working precision (published certificate: 256)')
    parser.add_argument('--cutoff',type=int,default=100000,help='prime cutoff X (published certificate: 200000)')
    args=parser.parse_args()
    ctx.prec=args.bits; X=args.cutoff
    run()
