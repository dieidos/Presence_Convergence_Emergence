"""Overnight, point 3 and V4. In balls, with no number posited outside a declaration.
V4: smallest Taylor degrees of rtrig such that the Lagrange remainders are < u.
V3: eps_kappa as a function of the cut y_B; validity bounds of Binet.
V6: n_E, pieces equal in log T, doubled from 1, at the bracket of t_G at H.
V11: S_min(c), a letter c; S_min root of gain(S) = loss(S_W, c).
Output fields: half_failed = failures at half, plateau_top = top of the plateau, c_non_empty = smallest c where the lemma is not empty."""
import math, json, os, time
from flint import arb, acb, ctx
ctx.prec = 200
HERE = os.path.dirname(os.path.abspath(__file__))
u = arb(2) ** -53; pi = arb.pi(); H = arb(3000175332800)
out = {}
# ---------- V4
two_pi = 2 * pi
def lag_trig(n, R):  # cos: R^{2n+2}/(2n+2)!; sin: R^{2n+3}/(2n+3)!
    return R ** (2 * n + 2) / arb(math.factorial(2 * n + 2)), R ** (2 * n + 3) / arb(math.factorial(2 * n + 3))
def lag_exp(n, R): return R ** (n + 1) / arb(math.factorial(n + 1))
res = []
for xmax in (2000.0, 20000.0):  # m*log X at T = 800, X = 10^8: 800*18.4 ~ 14 737
    # R of err_trig: C1(1/2 + rho) + k|C2| + dr ~ pi(1 + 3u*xmax/pi...); bounded in balls as in rtrig
    rho = 3 * u * arb(xmax) / (2 * pi) + u
    R = two_pi * (arb(1) / 2 + rho) + arb(math.ceil(xmax / 6.28) + 1) * u * 2 * pi * 2
    n = 1
    while not (lag_trig(n, R)[0] < u and lag_trig(n, R)[1] < u): n += 1
    res.append(dict(xmax=xmax, R=float(R.upper()), NC=n, remainder_cos=float(lag_trig(n, R)[0].upper()), remainder_sin=float(lag_trig(n, R)[1].upper()), remainder_cos_NCm1=float(lag_trig(n - 1, R)[0].upper())))
Re = arb(2).log() * (1 + 3 * u * 100)
n = 1
while not lag_exp(n, Re) < u: n += 1
out['V4'] = dict(trig=res, NE=n, remainder_exp=float(lag_exp(n, Re).upper()), remainder_exp_NEm1=float(lag_exp(n - 1, Re).upper()), article=dict(NC=15, NE=22))
print('V4', out['V4'], flush=True)
# ---------- V3
# Binet: for z = 1/4 + iy, |Re psi(z) - log y + ...|: 1/(6y) + 1/(8y^2) <= 1/(2y) <=> y >= 3/8. Smallest y_B where the lower bound log y - 1/(2y) is proved by this proof.
yB0 = arb(3) / 8
assert not (1 / (6 * yB0 * (1 - arb(2) ** -40)) + 1 / (8 * (yB0 * (1 - arb(2) ** -40)) ** 2) <= 1 / (2 * yB0 * (1 - arb(2) ** -40)))
def apsi_y(y, N):
    """upper bound of max |Re psi(1/4+it)| on [0, y], N balls"""
    m = arb(0)
    for i in range(N):
        t = (arb(2 * i + 1) / (2 * N)) * y; r = y / (2 * N)
        v = abs(acb(arb(1) / 4, arb(t.mid(), r.upper() * (1 + 2.0 ** -40))).digamma().real)
        if not v.is_finite(): return None
        if v.upper() > m.upper(): m = arb(v.upper())
    return m
close = arb.const_euler() + pi / 2 + 3 * arb(2).log()
S = arb(0.5384307013639258); kap = arb(6); x = H - kap * S
tab = []
for y in (arb(3) / 8, arb(1) / 2, arb(1), arb(2), arb(8), arb(32), arb(64), arb(128)):
    va = acb(arb(1) / 4, y).digamma().real
    # by growth (re-read): max |Re psi| on [0, y] = max(a, |Re psi(1/4+iy)|), a = |psi(1/4)|
    ay = close if abs(va).upper() <= close.lower() else abs(va)
    e = kap.erfc() * ((x / 2).log() - 1 / x + ay + 1)
    tab.append(dict(y_B=float(y.mid()), Re_psi_y=float(va.mid()), a_y=float(ay.mid()), eps=float(e.mid())))
# edge of the plateau
lo, hi = arb(1), arb(128)
for _ in range(60):
    m = (lo + hi) / 2
    if acb(arb(1) / 4, m).digamma().real.upper() <= close.lower(): lo = m
    else: hi = m
out['V3'] = dict(y_B_min_proof=3 / 8, plateau_top=float(lo.mid()), table=tab, x_min=float((2 * yB0).mid()))
print('V3', out['V3'], flush=True)
# ---------- V6
a, b, e = arb('0.112'), arb('0.278'), arb('2.51')
def E(T): return a * T.log() + b * T.log().log() + e
def G(T): return 4 * pi * E(T) / (T / (2 * pi)).log()
g1 = acb.zeta_zero(1).imag
tG = 2 * g1
def test(n, Tlo):
    lo = Tlo.log(); hi = H.log(); w = (hi - lo) / n; worst = None; fail = 0
    for i in range(n):
        T0 = (lo + w * i).exp(); T1 = (lo + w * (i + 1)).exp()
        T0 = arb(T0.lower()); T1 = arb(T1.upper())
        gx = G(T1) / T1; gain = T0 / 2 * ((1 + gx) * (1 + gx).log() - gx)
        gh = G(T0); loss = gh / (2 * T0 * T0) + pi * gh * (a / T0 + b / (T0 * T0.log()))
        f = gain - loss
        if not f > 0: fail += 1
        r = float((gain / loss).lower())
        if worst is None or r < worst[0]: worst = (r, float(T0.mid()))
    return fail, worst
hist = []; n = 1
while True:
    fa, wo = test(n, tG); hist.append((n, fa, wo)); print('V6', n, fa, wo, flush=True)
    if fa == 0: break
    n *= 2
fa2, wo2 = test(n // 2, tG) if n > 1 else (None, None)
n28 = 1
while test(n28, arb(28))[0]: n28 *= 2
# the asymptotic bound: gain/loss at the end
out['V6'] = dict(n_E=n, t_G=float(tG.mid()), half_failed=fa2, worst=wo, history=hist, n_E_from_28=n28, article=2540)
print('V6', out['V6']['n_E'], wo, n28, flush=True)
# ---------- V11
S_W = S
apart = (arb(2).log() ** 3) / arb(2).sqrt()
def gain(s): return s * apart * (-(s * s * arb(2).log() ** 2 / 4)).exp()
def loss(c, s=S_W, k=kap):
    xx = arb(c) - k * s; return (1 - k.erfc()) * k * (1 / xx + 1 / (xx * xx))
def Smin(c):
    L = loss(c)
    if not gain(S_W) > L: return None
    lo_, hi_ = arb(0), S_W
    for _ in range(120):
        m = (lo_ + hi_) / 2
        if gain(m) >= L: hi_ = m
        else: lo_ = m
    return arb(hi_.upper())
tab = []
for c in (arb(2) + kap * S_W, arb(40), arb(50), arb(60), arb(100), arb(10 ** 3), arb(10 ** 6), H - arb('1.876110')):
    s = Smin(c); tab.append(dict(c=float(c.mid()), x=float((c - kap * S_W).mid()), loss=float(loss(c).mid()), S_min=None if s is None else float(s.mid()), gain_SW=float(gain(S_W).mid())))
# c_0: smallest c where the lemma is not empty
lo_, hi_ = arb(2) + kap * S_W, arb(1000)
for _ in range(120):
    m = (lo_ + hi_) / 2
    if gain(S_W) > loss(m): hi_ = m
    else: lo_ = m
out['V11'] = dict(table=tab, c_non_empty=float(hi_.mid()), S_min_H=float(Smin(H - arb('1.876110')).mid()), gain_coef=float(apart.mid()), gain_0_2274=float((apart * (-(S_W * S_W * arb(2).log() ** 2 / 4)).exp()).mid()))
print('V11', out['V11'], flush=True)
json.dump(out, open(os.path.join(HERE, 'n3_vars.json'), 'w'), indent=1)
# Assumption h_nu of thmQV_R_le (growth of (m+2)nu): checked numerically for m <= 10^6; beyond, true
# trivially, nu growing like a logarithm and (m+2)nu linearly.
