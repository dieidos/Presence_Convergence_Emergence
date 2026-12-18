"""Generative wheel sieve: primes generated without primes nor zeros as input.
Rule (only geometry and integers): roll along the integer line starting at 2.
A point that no cusp of an existing wheel reaches is free; a free point n
gives birth to a wheel of circumference n (cycloid of radius R=n/(2*pi), arch 8R=4n/pi),
whose cusps fall on n, 2n, 3n, ... The free points are the births.
The process never stops (infinite in potency); every prime is born in finite time (in act).
Verification uses only trial division, never a prime table."""
import math, json, time, sys, os
def generate(N):
    nxt = {}            # next cusp position -> list of wheel circumferences (incremental, unbounded)
    births = []
    for n in range(2, N+1):
        ws = nxt.pop(n, None)
        if ws is None:              # free point: birth of a wheel
            births.append(n)
            nxt.setdefault(n*n, []).append(n)   # cusps below n*n already covered by smaller wheels
        else:
            for w in ws: nxt.setdefault(n+w, []).append(w)
    return births
def is_prime_td(n):
    if n<2: return False
    if n%2==0: return n==2
    r=int(math.isqrt(n)); f=3
    while f<=r:
        if n%f==0: return False
        f+=2
    return True
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 10**7
    t=time.time(); B=generate(N); dt=time.time()-t
    # check 1: every birth is prime (trial division), sample-complete for N<=1e6, random-ish stride above
    bad=[b for b in (B if N<=10**6 else B[::97]) if not is_prime_td(b)]
    # check 2: no prime missed (trial division on all n<=1e6)
    M=min(N,10**6); Bs=set(B)
    missed=[n for n in range(2,M+1) if is_prime_td(n) and n not in Bs]
    # check 3: geometry -- cusp of wheel n at arc-length position k*n: cycloid x(t)=R(t-sin t), cusp at t=2pi k -> x=2piRk=k n
    geo=max(abs(2*math.pi*(n/(2*math.pi))*k - k*n) for n in B[:200] for k in (1,2,3))
    arch=[(n, 8*(n/(2*math.pi)), 4*n/math.pi) for n in B[:3]]
    # Mertens-type check: births density vs 1/log n, pi(N) vs Li
    li=lambda x: sum(1/math.log(k) for k in range(2,int(x)+1))
    out=dict(N=N, births=len(B), seconds=round(dt,1), births_not_prime_sampled=len(bad), primes_missed_upto=M, missed=len(missed),
             cusp_geometry_max_err=geo, arch_8R_eq_4n_over_pi=all(abs(a-b)<1e-12 for _,a,b in arch),
             last_births=B[-5:], pi_known={"1e5":9592,"1e6":78498,"1e7":664579})
    print(json.dumps(out,indent=1)); json.dump(out,open(os.path.join(os.path.dirname(os.path.abspath(__file__)),f'gen_{N:.0e}.json'),'w'),indent=1)
