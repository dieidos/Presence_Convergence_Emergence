"""Certified public replay; exact decimal parameters, Arb zeros and LDL pivots.

Full +/- zeta spectrum, not just a finite positive-height list. The planted
world replaces two positive zeros AND their negative partners symmetrically.
See alicia_balls.md for the analytic tail bound and scope of certification.
No binary64 value participates in a sign decision.
"""
import argparse
import hashlib
import json
import time
from pathlib import Path
import flint
from flint import arb, acb, ctx

HERE = Path(__file__).resolve().parent


def show(x):
    return x.str(40)


def shell_tail(start, distance, S):
    """N(t)<=t^2 for t>=10; |Im gamma|<1/2.
    Sum over heights [start+k,start+k+1], k>=0.
    (start+k+1)^2 <= (start+1)^2*(k+1)^2.
    """
    assert start >= 10 and distance > 0
    r = (-2 * distance / S**2).exp()
    assert r < 1
    return ((start + 1)**2 * ((arb(1)/4-distance**2)/S**2).exp()
            * (1+r)/(1-r)**3)


def ldl(matrix):
    W = [row[:] for row in matrix]
    pivots = []
    for k in range(len(W)):
        d = W[k][k]
        pivots.append(show(d))
        if d < 0:
            return dict(status='negative', pivot_index=k, pivots=pivots)
        if not d > 0:
            return dict(status='undecided', pivot_index=k, pivots=pivots)
        for i in range(k+1, len(W)):
            for j in range(i, len(W)):
                W[i][j] = W[i][j] - W[i][k]*W[j][k]/d
                W[j][i] = W[i][j]
    return dict(status='positive_definite', pivots=pivots)


def run(bits):
    ctx.prec = bits
    # Include neighbours solely to choose boundaries containing exactly 120 zeros.
    allz = list(acb.zeta_zeros(9939, 122))
    assert all(z.real == arb(1)/2 for z in allz)
    zs = [z.imag for z in allz[1:-1]]
    assert all(zs[i] < zs[i+1] for i in range(len(zs)-1))
    L = ((allz[0].imag+zs[0])/2).mid()
    U = ((zs[-1]+allz[-1].imag)/2).mid()
    nL, nU = L.zeta_nzeros(), U.zeta_nzeros()
    assert nL == 9939 and nU == 10059
    assert arb(10).zeta_nzeros() == 0
    x = (zs[60]+zs[61])/2  # original indices 10000 and 10001
    centres = [x+arb(k)/5 for k in range(-7,8)]
    meta = dict(bits=bits, flint=flint.__version__, centre=show(x),
                lower_boundary=show(L), upper_boundary=show(U),
                counts=[str(nL.unique_fmpz()),str(nU.unique_fmpz())],
                zeros=[show(z) for z in zs])
    cases = []
    for ss in ('0.3','0.5','0.8','1.2'):
        S = arb(ss)
        cmin, cmax = centres[0].lower(), centres[-1].upper()
        assert cmin > L and cmax < U
        left = nL*((arb(1)/4-(cmin-L)**2)/S**2).exp()
        right = shell_tail(U,U-cmax,S)
        # Deliberately overbounds all negative-height zeros, even the ones in core.
        negative = shell_tail(arb(10),cmin+10,S)
        tail = (left+right+negative).upper()
        error = arb(0,tail)

        def vector(z):
            return [(-(z-c)*(z-c)/(2*S**2)).exp() for c in centres]

        # Use the exact Gaussian product identity for the real-zero core.
        W = [[arb(0) for _ in centres] for _ in centres]
        for i in range(15):
            for j in range(i,15):
                mid = (centres[i]+centres[j])/2
                diff = centres[i]-centres[j]
                pref = (-diff*diff/(4*S**2)).exp()
                val = pref*sum(((-(sign*z-mid)*(sign*z-mid)/S**2).exp()
                               for z in zs for sign in (1,-1)),arb(0))
                W[i][j] = W[j][i] = val
        removed = [vector(sign*z) for z in zs[60:62] for sign in (1,-1)]
        for ds in ('0.1','0.3'):
            delta = arb(ds)
            added = [vector(acb(sign*x,sg*delta))
                     for sign in (1,-1) for sg in (1,-1)]
            P = [[arb(0) for _ in centres] for _ in centres]
            for i in range(15):
                for j in range(i,15):
                    val = W[i][j]-sum((v[i]*v[j] for v in removed),arb(0))
                    val += sum(((v[i]*v[j]).real for v in added),arb(0))
                    P[i][j] = P[j][i] = val
            rows = []
            for m in range(8):
                inds = range(7-m,8+m)
                true = ldl([[W[i][j]+error for j in inds] for i in inds])
                plant = ldl([[P[i][j]+error for j in inds] for i in inds])
                rows.append(dict(n=2*m+1,true=true,planted=plant))
            nstar = next((r['n'] for r in rows
                          if r['true']['status']=='positive_definite'
                          and r['planted']['status']=='negative'),None)
            minimal = nstar is not None and all(
                r['planted']['status']=='positive_definite'
                for r in rows if r['n']<nstar)
            case = dict(S=ss,delta=ds,tail_per_entry=show(tail),
                        n_star=nstar,minimal_in_tested_odd_sizes=minimal,rows=rows)
            cases.append(case)
            print(f"bits={bits} S={ss} delta={ds} n*={nstar} "
                  + ' '.join(f"{r['n']}:{r['true']['status'][0]}/{r['planted']['status'][0]}" for r in rows),flush=True)
    return dict(metadata=meta,cases=cases)


if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--bits',type=int,default=1024)
    parser.add_argument('--output',default='alicia_balls.json')
    args=parser.parse_args()
    start=time.time()
    result=run(args.bits)
    result['elapsed_seconds']=time.time()-start
    result['script_sha256']=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    (HERE/args.output).write_text(json.dumps(result,indent=2),encoding='utf-8')
    print('saved',args.output,'seconds',result['elapsed_seconds'],flush=True)
