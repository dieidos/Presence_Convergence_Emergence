"""Part B: the form W on the side of the primes, in floats (exploration) and in balls (certification).
W_ab = sum_{+-a,+-b} A(a',b') k_S((a'+b')/2), k_S through the side of the primes alone. No zero in W.
Floats: libm, exploration only. Balls: log in Arb, cos and exp by rtrig (read from ../../01_Illustration_of_method/, without writing)."""
import os, sys, math, json, time
sys.dont_write_bytecode = True
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import mpmath as mp
from flint import arb, acb, ctx

ctx.prec = 96
HERE = os.path.dirname(os.path.abspath(__file__))
# the certificate folder of the 385 wheels: check/5_The_P_cycle/52_Certified_window/01_Illustration_of_method (rtrig.py, weil_blocks385.json)
CERT = os.path.join(os.path.dirname(os.path.dirname(HERE)), '01_Illustration_of_method')
pi_ = math.pi
A_T, B_T, E_T = arb('0.112'), arb('0.278'), arb('2.51')
u = 2.0 ** -53


def prime_powers(X):
    r = np.ones(X + 1, bool); r[:2] = False
    for i in range(2, math.isqrt(X) + 1):
        if r[i]: r[i * i::i] = False
    P = np.flatnonzero(r)
    ns = [P]; ps = [P]
    for p in P[P <= math.isqrt(X)].tolist():
        v = p * p; L = []
        while v <= X:
            L.append(v); v *= p
        if L:
            ns.append(np.array(L)); ps.append(np.full(len(L), p))
    return np.concatenate(ns), np.concatenate(ps)


def gram_mids(T):
    """Arithmetic midpoint of each arch [g_{k-1}, g_k], from the arch that contains gamma_1 up to the last midpoint <= T."""
    g1 = float(acb.zeta_zero(1).imag.mid())
    G = []; k = -1
    while True:
        g = float(mp.grampoint(k))
        G.append(g)
        if len(G) >= 2 and (G[-1] + G[-2]) / 2 > T: break
        k += 1
    G = np.array(G); m = (G[:-1] + G[1:]) / 2
    keep = G[1:] > g1
    m = m[keep]
    return m[m <= T]


class Float:
    """k_S in floats on a grid: archimedean part tabulated by digamma, sum over the primes by numpy."""
    _psi = None

    def __init__(self, S, X, pp=None, rmax=1000):
        self.S = S; self.X = X
        n, p = pp if pp is not None else prime_powers(X)
        self.L = np.log(n.astype(float)); self.w = np.log(p.astype(float)) / np.sqrt(n.astype(float)) * np.exp(-(S * self.L) ** 2 / 4)
        self.psi = float(np.sum(np.log(p.astype(float))))
        if Float._psi is None or Float._psi[0] != rmax:
            r = np.arange(-rmax, rmax, 1 / 128)     # dyadic step; the trapezoid on a Gaussian is exponentially accurate
            Float._psi = (rmax, r, np.array([float(acb(0.25, 0.5 * float(x)).digamma().real.mid()) for x in r]))
        self.r = Float._psi[1]; self.rpsi = Float._psi[2]
        self.tail = tail_float(S, X, self.psi)
        self.memo = {}

    def k(self, m):
        S = self.S; m = float(m)
        if m in self.memo: return self.memo[m]
        hpi = 2 * np.real(np.exp(-((0.5j - m) / S) ** 2))
        lo = np.searchsorted(self.r, m - 12 * S); hi = np.searchsorted(self.r, m + 12 * S)
        rr = self.r[lo:hi]
        arch = np.sum(np.exp(-((rr - m) / S) ** 2) * self.rpsi[lo:hi]) * (rr[1] - rr[0]) / (2 * pi_)
        g0 = S / (2 * math.sqrt(pi_))
        v = hpi + arch - g0 * math.log(pi_) - 2 * g0 * float(np.sum(self.w * np.cos(m * self.L)))
        self.memo[m] = v
        return v

    def W(self, C):
        S = self.S; n_ = len(C); M = np.zeros((n_, n_))
        for i in range(n_):
            for j in range(i, n_):
                a, b = C[i], C[j]
                A1 = math.exp(-(a - b) ** 2 / (4 * S * S))
                if A1 >= 2.0 ** -60:
                    M[i, j] = M[j, i] = 2 * A1 * self.k((a + b) / 2)       # mirror e^{-(a+b)^2/4S^2}: below rounding, exploration
        return M

    def radius_norm(self, C):
        """Norm of the perturbation due to the tail (row sums)."""
        S = self.S; g0 = S / (2 * math.sqrt(pi_)); C = np.asarray(C)
        R = 2 * 2 * g0 * self.tail * (np.exp(-np.subtract.outer(C, C) ** 2 / (4 * S * S)) + np.exp(-np.add.outer(C, C) ** 2 / (4 * S * S)))
        return float(np.max(R.sum(1)))


def tail_float(S, X, psi):
    Sa = arb(S); LX = arb(X).log()
    f = arb(X).rsqrt() * (-(Sa * LX) ** 2 / 4).exp()
    I = arb.pi().sqrt() / Sa * (1 / (4 * Sa * Sa)).exp() * (Sa * LX / 2 - 1 / (2 * Sa)).erfc()
    th = arb(4).log() * (1 + LX / arb(2).log() / arb(X).sqrt())
    return float((-arb(psi) * (1 - arb(2) ** -30) * f + th * (arb(X) * f + I)).upper())


def nu_ball(t):
    t = arb(max(float(arb(t).upper()), 10.0))     # no zero below 14; Trudgian holds for T >= e
    return ((t + 1) / (2 * arb.pi())).log() / (2 * arb.pi()) + 2 * (A_T * (t + 1).log() + B_T * (t + 1).log().log() + E_T) + 1


def kabs_bound(m, S):
    """sum_rho |e^{-(gamma-m)^2/S^2}| <= e^{1/4S^2} sum_{j in Z, unit slices} nu*e^{-dist^2/S^2}, zeros of both signs, |Im gamma| < 1/2. Geometric remainder in balls."""
    S = arb(S); m = abs(arb(m)); tot = arb(0); j = 0
    while True:
        # slices [m+j, m+j+1[ and ]m-j-1, m-j], distance >= j. The negative side of the zeros is farther: covered by the same slices of |x|.
        t = 2 * nu_ball(m + j + 1) * (-(arb(j) ** 2) / (S * S)).exp()
        tot += t
        if j > 2 and t < arb(2) ** -80 * tot: break
        j += 1
    q = (-(2 * arb(j) + 1) / (S * S)).exp()
    return (1 / (4 * S * S)).exp() * (tot + t * q * (2 - q) / (1 - q) ** 2)


def cross_norm(Ci, Cj, S):
    """||C_ij|| <= sqrt(||C||_1 ||C||_inf), entry <= 2 A(a,b) K((a+b)/2) + 2 A(a,-b) K((a-b)/2), K = kabs_bound."""
    Sa = arb(S)
    r = [arb(0)] * len(Ci); c = [arb(0)] * len(Cj)
    for i, a in enumerate(Ci):
        for j, b in enumerate(Cj):
            a_, b_ = arb(a), arb(b)
            e = 2 * (-(a_ - b_) ** 2 / (4 * Sa * Sa)).exp() * kabs_bound((a_ + b_) / 2, S) + 2 * (-(a_ + b_) ** 2 / (4 * Sa * Sa)).exp() * kabs_bound((a_ - b_) / 2, S)
            r[i] += e; c[j] += e
    n1 = max(float(x.upper()) for x in r); n2 = max(float(x.upper()) for x in c)
    return math.sqrt(n1 * n2) * (1 + 2 ** -40)


def load_rtrig():
    """rtrig read from the certificate folder and executed in memory: nothing is written there."""
    src = open(os.path.join(CERT, 'rtrig.py'), encoding='utf-8').read()
    if os.environ.get('T3_NC'):      # V4: degrees by the law "remainder < u", substituted in memory
        src = src.replace('NC=15', 'NC=' + os.environ['T3_NC']).replace('NE=22', 'NE=' + os.environ['T3_NE'])
    ns = {'__name__': 'rtrig'}
    exec(compile(src, 'rtrig.py', 'exec'), ns)
    ctx.prec = 96
    return ns


class Ball:
    """W in balls, in the manner of cert_rt2; tail with -psi_low(X)f(X) if sharp, else that of cert_rt2."""

    def __init__(self, S, X, sharp=True):
        rt = load_rtrig(); self.rt = rt
        self.S = S; self.X = X; self.Sa = arb(S)
        n, p = prime_powers(X)
        lp_memo = {}
        LQ = np.empty(len(n)); lp = np.empty(len(n))
        psi = arb(0)
        for i, (ni, pi_) in enumerate(zip(n.tolist(), p.tolist())):
            v = lp_memo.get(pi_)
            if v is None:
                v_b = arb(pi_).log(); v = (float(v_b.mid()), v_b); lp_memo[pi_] = v
            lp[i] = v[0]; psi += v[1]
            LQ[i] = v[0] if ni == pi_ else float(arb(ni).log().mid())
        self.LQ = LQ; self.nq = len(n)
        q = n.astype(float)
        ARG = (S * LQ) ** 2 / 4
        self.WQ = lp / np.sqrt(q) * rt['rexp_neg'](ARG)
        self.relL = u; self.relW = rt['err_weight'](float(ARG.max()))
        Sa = self.Sa; lX = arb(X).log()
        phi = arb(X).rsqrt() * (-(Sa * lX) ** 2 / 4).exp()
        I = arb.pi().sqrt() / Sa * (1 / (4 * Sa * Sa)).exp() * (Sa * lX / 2 - 1 / (2 * Sa)).erfc()
        th = arb(4).log() * (1 + lX / arb(2).log() / arb(X).sqrt())
        self.TAIL = (-psi * phi if sharp else arb(0)) + th * (arb(X) * phi + I)
        self.g0 = Sa / (2 * arb.pi().sqrt())
        self.memo = {}

    def arch(self, mb):
        Sa = self.Sa
        f = lambda z, an: (-((z - mb) / Sa) ** 2).exp() * ((acb(0.25) + acb(0, 0.5) * z).digamma() + (acb(0.25) - acb(0, 0.5) * z).digamma()) / 2
        kap = 1
        # cut: smallest integer kappa at which the Gaussian tail falls below 2^-60
        while not (arb(-(kap ** 2)).exp() * ((2 + abs(mb) + 2 * kap * Sa).log() + 8) < arb(2) ** -60): kap += 1
        I = acb.integral(f, mb - kap * Sa, mb + kap * Sa, rel_tol=2.0 ** -60)
        tail = Sa * arb.pi().sqrt() * arb(-(kap ** 2)).exp() * ((2 + abs(mb) + 2 * kap * Sa).log() + 8)
        return arb(I.real.mid(), I.real.rad() + tail.upper()) / (2 * arb.pi())

    def k(self, a, b):
        """k_S((a + b)/2) in balls, midpoint exact as a ball."""
        key = (max(a, b), min(a, b))
        if key in self.memo: return self.memo[key]
        mb = (arb(a) + arb(b)) / 2; m = float(mb.mid())
        V5 = bool(os.environ.get('T3_V5'))
        dm = math.nextafter(float((abs(mb - arb(m))).upper()), math.inf) if V5 else float((abs(mb - arb(m))).upper()) * (1 + 1e-9)
        Sa = self.Sa
        hpi = 2 * ((-((acb(0, 0.5) - acb(mb)) / acb(Sa)) ** 2).exp()).real
        ar = self.arch(mb)
        x = m * self.LQ
        EC, _ = self.rt['err_trig'](float(np.abs(x).max()) * (1 + 4 * u) + 1)
        prim_f = float(np.sum(self.WQ * self.rt['rcos'](np.abs(x))))
        e_terms = (float(np.sum(self.WQ * self.relW)) + float(np.sum(self.WQ * (abs(m) * self.LQ * (self.relL + u) + EC + dm * self.LQ * (1 + 4 * u))))) * (1 + 1e-9)
        e_sum = (self.nq - 1) * u * float(np.sum(self.WQ)) * 1.01
        if V5:   # V5: count of operations times u. gamma_m = mu/(1 - mu); a sum of n floats costs gamma_{n-1}; a term costs at most 12 operations
            g = lambda k: arb(k) * arb(u) / (1 - arb(k) * arb(u))
            n_ = self.nq
            sW = arb(float(np.sum(self.WQ))) * (1 + g(n_ + 12))
            te = arb(float(np.sum(self.WQ * self.relW))) + arb(float(np.sum(self.WQ * (abs(m) * self.LQ * (self.relL + u) + EC + dm * self.LQ * (1 + 4 * u)))))
            e_terms = float((te * (1 + g(n_ + 12))).upper())
            e_sum = float((g(n_ - 1) * sW * (1 + arb(EC))).upper())
        # tail: |sum_{n>X}| <= TAIL, ball centred at 0 of radius TAIL
        prim = arb(prim_f, e_terms + e_sum) + arb(0, math.nextafter(float(self.TAIL.upper()), math.inf))
        v = hpi + ar - self.g0 * arb.pi().log() - 2 * self.g0 * prim
        self.memo[key] = v
        return v

    def W(self, C):
        Sa = self.Sa; n_ = len(C); M = [[None] * n_ for _ in range(n_)]
        for i in range(n_):
            for j in range(i, n_):
                a, b = C[i], C[j]
                A1 = (-(arb(a) - arb(b)) ** 2 / (4 * Sa * Sa)).exp(); A2 = (-(arb(a) + arb(b)) ** 2 / (4 * Sa * Sa)).exp()
                K2 = 2 * A2 * kabs_bound((arb(a) - arb(b)) / 2, self.S)     # mirror pair: bounded without zeros
                if A1 < arb(2) ** -60:                                       # off the band: bounded without zeros, without a sum over primes
                    e = 2 * A1 * kabs_bound((arb(a) + arb(b)) / 2, self.S) + K2
                    v = arb(0, math.nextafter(float(e.upper()), math.inf))
                else:
                    v = 2 * A1 * self.k(a, b) + arb(0, math.nextafter(float(K2.upper()), math.inf))
                M[i][j] = M[j][i] = v
        return M


def chol_ok(M, mu):
    k = len(M); L = [[arb(0)] * k for _ in range(k)]
    for i in range(k):
        for j in range(i + 1):
            s = M[i][j] - (arb(mu) if i == j else arb(0))
            for t in range(j): s -= L[i][t] * L[j][t]
            if i == j:
                if not s > 0: return False
                L[i][i] = s.sqrt()
            else:
                L[i][j] = s / L[j][j]
    return True


def mu_proved(M):
    """Largest dyadic mu reached by the bisection on Cholesky, from the floating lambda_min; stops when the gain falls below the largest radius."""
    F = np.array([[float(x.mid()) for x in row] for row in M])
    lam = float(np.linalg.eigvalsh(F)[0])
    rad = max(float(x.rad()) for row in M for x in row)
    if lam <= 0 or not chol_ok(M, 0.0): return 0.0, lam, rad
    lo, hi = 0.0, lam
    while hi - lo > rad / 64 or (lo == 0.0 and hi > 2.0 ** -60):         # display resolution; if Cholesky passes at 0, one looks for a mu > 0; the returned mu stays a proved lower bound
        mid = (lo + hi) / 2
        if chol_ok(M, mid): lo = mid
        else: hi = mid
    return lo, lam, rad
