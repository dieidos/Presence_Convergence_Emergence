"""Rigorous (arb) evaluation of the mean-value / Chebyshev bound.
Sums over prime powers n <= X in arb; tails n > X by partial summation with
psi(x) <= theta_X x (x >= X), closed forms with erfc."""
import sys, time
import numpy as np
from flint import arb, ctx
ctx.prec = 80

X = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7

def sieve(n):
    s = np.ones(n + 1, dtype=bool); s[:2] = False
    for i in range(2, int(n**0.5) + 1):
        if s[i]: s[i*i::i] = False
    return np.nonzero(s)[0]

ps = sieve(X)
# prime powers: (n, log p)
pp = []
for p in ps.tolist():
    q = p
    while q <= X:
        pp.append((q, p)); q *= p
pp.sort()
print("X", X, "prime powers", len(pp), flush=True)
logp = {}
lam = []   # (log n, log p) as arb
for n, p in pp:
    if p not in logp: logp[p] = arb(p).log()
    lam.append((arb(n).log(), logp[p]))
psiX = sum((lp for _, lp in lam), arb(0))
L = arb(X).log()
theta = arb(4).log() * (1 + L / arb(2).log() / arb(X).sqrt())
pi = arb.pi()
C1_pre = pi * (1 + arb(2) / 3 * (arb(6) / 5).sqrt()).sqrt()   # Preissmann
C1_mv = 3 * pi / 2                                            # Montgomery-Vaughan
a_psi = arb("4.2283")
kappa = 6

_cache={}
def sums(S):
    if S in _cache: return _cache[S]
    r=_sums(S); _cache[S]=r; return r
def _sums(S):
    S = arb(S); S2 = S * S
    B = arb(0); s2 = arb(0); Q = arb(0)
    for ln, lp in lam:
        e4 = (-S2 * ln * ln / 4).exp()
        e2 = e4 * e4
        B += lp * (-ln / 2).exp() * e4
        s2 += lp * lp * (-ln).exp() * e2
        Q += lp * lp * e2
    # tails, g decreasing on [X,oo): sum_{n>X} Lambda g <= -psi(X)g(X)+theta(Xg(X)+int_X^oo g)
    Xa = arb(X)
    # B: g = x^{-1/2} e^{-S^2u^2/4}
    g = (-L / 2).exp() * (-S2 * L * L / 4).exp()
    I = (1 / (4 * S2)).exp() * pi.sqrt() / S * ((S / 2) * (L - 1 / S2)).erfc()
    B += -psiX * g + theta * (Xa * g + I)
    # s2 (= 2 sigma^2): Lambda^2 <= Lambda log n, g = u x^{-1} e^{-S^2u^2/2}, decreasing for u>=1
    g = L / Xa * (-S2 * L * L / 2).exp()
    I = (-S2 * L * L / 2).exp() / S2
    s2 += -psiX * g + theta * (Xa * g + I)
    # Q: g = u e^{-S^2u^2/2}, decreasing for u >= 1/S
    assert L * S > 1
    m = 1 / S2; a = L - m
    g = L * (-S2 * L * L / 2).exp()
    I = (1 / (2 * S2)).exp() * ((-S2 * a * a / 2).exp() / S2 + m * (pi / 2).sqrt() / S * (a * S / arb(2).sqrt()).erfc())
    Q += -psiX * g + theta * (Xa * g + I)
    return B, s2 / 2, Q

def A(S, T):
    S = arb(S); T = arb(T)
    c = T - kappa * S
    eps = arb(kappa).erfc() * (a_psi + 3 + 2 * (2 + T + kappa * S).log()) + S * arb(-kappa**2).exp() / pi.sqrt()
    pole = 4 * pi.sqrt() / S * ((arb(1) / 4 - T * T) / (S * S)).exp()
    return (c / (2 * pi)).log() - 2 / c - eps - pole

def bound(S, T, C1, sm):
    B, sig2, Q = sm
    M = sig2 * (arb(T) + C1) + C1 * Q + B * B / (2 * arb(2).log())
    D = A(S, T)
    assert D > 0
    return M, 4 * M / (D * D) / arb(T)

H = 3000175332800
if __name__ == "__main__":
    Ss = [0.54, 0.45, 0.4, 0.35, 0.3, 0.25, 0.2, 0.15, 0.1]
    for S in Ss:
        t = time.time(); sm = sums(S)
        B, sig2, Q = sm
        row = [S, B.upper(), sig2.upper(), Q.upper()]
        for T in (H, 10**20):
            M, r = bound(S, T, C1_pre, sm)
            _, r0 = bound(S, T, C1_mv, sm)
            row += [A(S, T).lower(), r.upper(), r0.upper()]
        print(" ".join(f"{float(v):.6g}" for v in row), f"[{time.time()-t:.0f}s]", flush=True)
