"""S_W and mu* re-certified entirely in balls, with no float in the decision: python3 sw_arb.py
Bracket A_kappa(S, c) - 2B(S) - poles of theorem W at c = H - mu*, S = S_W (prime powers up to X = 10^8, tail in closed form),
with A_kappa = log(x/2pi) - 1/x - (log(x/2) - 1/x + a_psi + 1) erfc kappa, x = c - kappa*S, a_psi = gamma + pi/2 + 3 log 2,
and ratios R(mu*, D_mu*, S_W) < 1, R(d_1, gamma_1, S_W) < 1 of theorem V, at the values printed in the article.
Output fields: prime_powers = prime powers counted, head, tail, bracket_margin = margin of the bracket, bracket_positive."""
import json, math, time
import numpy as np
from flint import arb, acb, ctx
ctx.prec = 200
H = 3000175332800; X = 10 ** 8
SW = arb(0.5384307013639258)          # this double is an exact dyadic rational
MU = arb('1.876110'); D1 = arb('14.17350'); KAPPA = 6
a_, b_, e_ = arb('0.112'), arb('0.278'), arb('2.51')
t0 = time.time()


def E(T):
    T = arb(T); return a_ * T.log() + b_ * T.log().log() + e_


def nu(t):
    t = arb(t); return ((t + 1) / (2 * arb.pi())).log() / (2 * arb.pi()) + 2 * E(t + 1) + 1


def G(T):
    T = arb(T); return 4 * arb.pi() * E(T) / (T / (2 * arb.pi())).log()


r = math.isqrt(X); s = np.ones(r + 1, bool); s[:2] = False
for i in range(2, math.isqrt(r) + 1):
    if s[i]:
        s[i * i::i] = False
base = np.flatnonzero(s).tolist()
q = SW * SW / 4
Bh = arb(0); psi = arb(0); count = 0
logs = {p: arb(p).log() for p in base}
Bsz = 10 ** 7
for A in range(0, X + 1, Bsz):
    Bn = min(A + Bsz, X + 1); seg = np.ones(Bn - A, bool)
    if A < 2:
        seg[:2 - A] = False
    for p in base:
        st = max(p * p, ((A + p - 1) // p) * p)
        if st < Bn:
            seg[st - A::p] = False
    for n in (np.flatnonzero(seg) + A).tolist():
        ln = arb(n).log()
        Bh += ln * arb(n).rsqrt() * (-(q * ln * ln)).exp(); psi += ln; count += 1
    print('slice', A, round(time.time() - t0), flush=True)
for p in base:
    v = p * p
    while v <= X:
        ln = arb(v).log()
        Bh += logs[p] * arb(v).rsqrt() * (-(q * ln * ln)).exp(); psi += logs[p]; count += 1
        v *= p
LX = arb(X).log(); S = SW
f = arb(X).rsqrt() * (-(q * LX * LX)).exp()
intg = arb.pi().sqrt() / S * (1 / (4 * S * S)).exp() * (S * LX / 2 - 1 / (2 * S)).erfc()
th = arb(4).log() * (1 + LX / arb(2).log() / arb(X).sqrt())
T = -psi * f + th * (arb(X) * f + intg)
c = arb(H) - MU; k = arb(KAPPA); cm = c - k * S
apsi = arb.const_euler() + arb.pi() / 2 + 3 * arb(2).log()   # |psi(1/4)|; Re psi(1/4 + iy) increases in y
assert abs(acb(arb('0.25')).digamma().real + apsi) < arb(10) ** -50
eps = k.erfc() * ((cm / 2).log() - 1 / cm + apsi + 1)
poles = 4 * arb.pi().sqrt() / S * ((arb('0.25') - c ** 2) / (S * S)).exp()
margin = (cm / (2 * arb.pi())).log() - 1 / cm - eps - 2 * (Bh + T) - poles


def R(mu, D, sig):
    tot = arb(0); j = 0
    while True:
        term = nu(H + j) * (((arb(1) / 4 + D * D - (mu + j) ** 2) / (sig * sig)).exp() + ((arb(1) / 4 + D * D - (arb(H) + j) ** 2) / (sig * sig)).exp())
        tot += term
        if j > 2 and term < arb(2) ** -120 * tot:
            break
        j += 1
    qq = (-(2 * (mu + j) + 1) / (sig * sig)).exp()
    return tot + term * qq * (2 - qq) / (1 - qq) ** 2


g = G(arb(H) - D1)
for _ in range(60):
    g = G(arb(H) - D1 - g - 1)
G1 = arb(g.upper()) + arb(10) ** -30
assert G(arb(H) - D1 - G1 - 1) <= G1
g1 = acb.zeta_zero(1).imag
Dmu = G1 / 2 if MU >= G1 / 2 else G1
Rmu = R(MU, Dmu, SW); Rd = R(D1, g1, SW)
out = dict(S_W=str(SW), mu=str(MU), d1=str(D1), prime_powers=count, head=str(Bh), tail=str(T), theta=str(th), a_psi=str(apsi), epsilon=str(eps),
           bracket_margin=str(margin), bracket_positive=bool(margin > 0), G1=str(G1), R_mu=str(Rmu), R_mu_lt_1=bool(Rmu < 1), R_d1=str(Rd), R_d1_lt_1=bool(Rd < 1), seconds=round(time.time() - t0))
json.dump(out, open('sw_arb.json', 'w'), indent=1); print(out, flush=True)
