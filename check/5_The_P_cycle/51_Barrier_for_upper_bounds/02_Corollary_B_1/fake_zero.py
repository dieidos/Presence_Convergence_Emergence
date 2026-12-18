# Effect of one fake off-line zero on the error (psi(x) - x)/sqrt(x), for x up to 10^7 (calculation only).
import numpy as np
N=10**7; s=np.ones(N+1,bool); s[:2]=False
for i in range(2,int(N**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]
# true psi: sum of log p over the prime powers <= x
lam=np.zeros(N+1)
for p in P:
    q=p
    while q<=N: lam[q]=np.log(p); q*=p
psi=np.cumsum(lam)
xs=np.unique(np.logspace(1,7,3000).astype(int))
err_true=(psi[xs]-xs)/np.sqrt(xs)
gf=30.0   # fake zero inserted at height 30
def fake_term(x,beta):
    # pair of symmetric zeros beta+-i*gamma and (1-beta)+-i*gamma (functional equation)
    out=0
    for b in (beta,1-beta):
        r=b+1j*gf
        out=out+2*np.real(np.exp(r*np.log(x))/r)
    return out
print("True world: max |psi(x)-x|/sqrt(x) for x<=10^7 =",round(np.abs(err_true).max(),2))
for beta in (0.6,0.75):
    e=err_true-fake_term(xs.astype(float),beta)/np.sqrt(xs)
    for X in (10**3,10**5,10**7):
        m=xs<=X
        print(f"beta={beta}: max|deviation|/sqrt(x) up to {X:>8} = {np.abs(e[m]).max():7.2f}")
# concrete consequence: deviation from the expected number of primes
for beta in (0.6,0.75):
    X=10**7; d=fake_term(float(X),beta)
    print(f"beta={beta}: at x=10^7, the fake zero shifts psi by {d:+.0f}  (~ {abs(d)/np.log(X):.0f} primes)")
