"""Shared pieces of the window computations: prime powers, phases at a height (cached in cache/), double-precision pilot of g_w.
Nothing here decides a certificate."""
import math, os, time
from pathlib import Path
import numpy as np
from flint import arb, ctx
ctx.prec = 128
H = 3000175332800
SCRATCH = Path(__file__).parent / 'cache'; SCRATCH.mkdir(exist_ok=True)
A_T, B_T, E_T = .112, .278, 2.51


def base_primes(r):
    s = np.ones(r + 1, bool); s[:2] = False
    for i in range(2, math.isqrt(r) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.flatnonzero(s)


def lambda_terms(X):
    """(n, p) arrays for all prime powers n <= X."""
    r = math.isqrt(X); base = base_primes(r); ns = []; ps = []; B = 10 ** 7
    for A in range(0, X + 1, B):
        E = min(A + B, X + 1); seg = np.ones(E - A, bool)
        if A < 2:
            seg[:2 - A] = False
        for p in base.tolist():
            st = max(p * p, ((A + p - 1) // p) * p)
            if st < E:
                seg[st - A::p] = False
        P = np.flatnonzero(seg) + A; ns.append(P); ps.append(P)
    pw = []; pb = []
    for p in base.tolist():
        v = p * p
        while v <= X:
            pw.append(v); pb.append(p); v *= p
    ns.append(np.array(pw, np.int64)); ps.append(np.array(pb, np.int64))
    return np.concatenate(ns).astype(np.int64), np.concatenate(ps).astype(np.int64)


def phases(X, T=H):
    """L = log n, Lam = Lambda(n), ph = T log n mod 2pi, in double from balls; cached in cache/."""
    f = SCRATCH / f'ph_{X}_{T}.npz'
    if f.exists():
        d = np.load(f)
        return d['n'], d['L'], d['Lam'], d['ph'], float(d['rad'])
    n, p = lambda_terms(X); N = len(n); L = np.empty(N); Lam = np.empty(N); ph = np.empty(N); rad = 0.
    two = 2 * arb.pi(); Ta = arb(T)
    for j in range(N):
        a = int(n[j]); l = arb(a).log(); x = Ta * l; x = x - (x / two).floor() * two
        L[j] = float(l.mid()); ph[j] = float(x.mid()); Lam[j] = L[j] if int(p[j]) == a else math.log(int(p[j]))
        rad = max(rad, float(x.rad()))
    np.savez(f, n=n, L=L, Lam=Lam, ph=ph, rad=rad)
    return n, L, Lam, ph, rad


def tail0(S, X0, psi, th=None):
    """Upper bound of sum_{n>X0} Lambda(n) n^-1/2 e^{-S^2 log^2 n/4}; same closed form as common_tour.tails, k = 0."""
    S = arb(S); LX = arb(X0).log(); al = S * S / 4; u0 = 1 / (S * S); b = LX - u0
    if th is None:
        x = arb(X0); th = arb(4).log() * (1 + x.log() / arb(2).log() / x.sqrt())
    I0 = (arb.pi() / al).sqrt() / 2 * (al.sqrt() * b).erfc() * (1 / (4 * S * S)).exp()
    f = arb(X0).rsqrt() * (-(al * LX * LX)).exp()
    return float((-arb(psi) * f + th * (arb(X0) * f + I0)).upper())


def Efn(T):
    l = math.log(T); return A_T * l + B_T * math.log(l) + E_T


def Dfn(T):
    return (math.log(T) - math.log(2 * math.pi)) / (2 * math.pi) + 1 / T


def Phi(y, S, T):
    return (2 * Efn(T) + 1) * math.exp((.25 - y * y) / (S * S)) + Dfn(T) * math.exp(1 / (4 * S * S)) * S * math.sqrt(math.pi) / 2 * math.erfc(y / S)


def U_grid(S, t, a, b=.5, n=2001):
    d = np.linspace(a, b, n)
    return float(np.max(2 * np.exp((d * d - t * t) / (S * S)) * np.cos(2 * t * d / (S * S))))


def g_solve(S, t, Qbar, a, A=None, T=None, U=None):
    """Smallest g > t with (S/2 sqrt pi)(A - 2 Qbar) - U - Phi(g-t) - Phi(g+t) > 0; None if impossible."""
    T = T or H + 20.; A = A if A is not None else math.log(H / (2 * math.pi))
    ex = S / (2 * math.sqrt(math.pi)) * (A - 2 * Qbar) - (U_grid(S, t, a) if U is None else U)
    f = lambda g: ex - Phi(g - t, S, T) - Phi(g + t, S, T)
    if ex <= 0 or f(14.) <= 0:
        return None
    lo, hi = t, 14.
    if f(lo + 1e-12) > 0:
        return t
    for _ in range(50):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if f(m) > 0 else (m, hi)
    return hi
