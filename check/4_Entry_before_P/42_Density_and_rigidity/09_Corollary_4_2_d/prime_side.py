"""Prime side of the Weil explicit formula for h(r) = e^{-(r-c)^2/S^2}: the smoothed density k_S(c) = sum_rho e^{-(gamma-c)^2/S^2}
(sum over all zeros, ordinates gamma and -gamma), computed WITHOUT zeros, for run.py (API: k(S, u), u a numpy array).
  k_S(c) = h(i/2) + h(-i/2) - (S/2 sqrt(pi)) log pi + (1/2pi) int h(r) Re psi(1/4 + ir/2) dr - (S/sqrt(pi)) sum_{n <= X} Lambda(n) n^{-1/2} e^{-S^2 log^2 n/4} cos(c log n)
(g^(log n) = (S/2 sqrt(pi)) e^{-S^2 log^2 n/4} cos(c log n), factor 2 on the prime side; same formula as weil_pair of the common module).
Re psi(1/4 + ir/2): python-flint (acb.digamma) on a grid of step 0.01 of [-1000, 1000], trapezoidal integral on |r - c| <= 12S.
Primes: n <= X (X = 10^6 by default; environment variable PRIME_SIDE_X to change it). Double precision,
unbounded truncation of the primes: this is a numerical computation, not a bound. Cache by (S, u rounded to 10^-12).
Check: python -I prime_side.py -> agreement with the sum over the first 500 zeros (../../../data/gammas.npy) where they dominate.
"""
import os, sys, math, json
import numpy as np
from flint import acb, arb

X = int(float(os.environ.get('PRIME_SIDE_X', '1e6'))); STEP = 0.01; RMAX = 1000.0

def _primepowers(X):
    s = np.ones(X + 1, bool); s[:2] = False
    for p in range(2, math.isqrt(X) + 1):
        if s[p]: s[p * p::p] = False
    n, lam = [], []
    for p in np.nonzero(s)[0].tolist():
        q = p; lp = math.log(p)
        while q <= X: n.append(q); lam.append(lp); q *= p
    n = np.array(n, float); return np.log(n), np.array(lam) / np.sqrt(n)
LOGN, AW = _primepowers(X)
_R = np.arange(-RMAX, RMAX + STEP / 2, STEP)
_PSI = np.array([acb(arb(0.25), arb(float(r) / 2)).digamma().real.mid().__float__() for r in _R])
_cache = {}

def _k1(S, c):
    sq = math.sqrt(math.pi)
    poles = 2 * math.exp((0.25 - c * c) / S**2) * math.cos(c / S**2)          # h(+-i/2) = e^{-(c -+ i/2)^2/S^2}
    i0 = int(np.searchsorted(_R, c - 12 * S)); i1 = int(np.searchsorted(_R, c + 12 * S))
    r = _R[i0:i1]; arch = np.trapezoid(np.exp(-((r - c) / S)**2) * _PSI[i0:i1], r) / (2 * math.pi)
    prim = float(AW @ (np.exp(-(S * LOGN)**2 / 4) * np.cos(c * LOGN)))
    return poles + arch - S / (2 * sq) * math.log(math.pi) - S / sq * prim

def k(S, u):
    u = np.atleast_1d(np.asarray(u, float)); out = np.empty(len(u))
    for i, c in enumerate(u):
        key = (S, round(float(c), 12))
        if key not in _cache: _cache[key] = _k1(S, float(c))
        out[i] = _cache[key]
    return out

if __name__ == '__main__':
    here = os.path.dirname(os.path.abspath(__file__))
    G = np.load(os.path.join(here, '..', '..', '..', 'data', 'gammas.npy')); res = {}
    for S in (0.5, 1.0):
        u = np.arange(20.0, 700.0, 0.37)
        kz = np.array([np.exp(-((G - c) / S)**2).sum() + np.exp(-((G + c) / S)**2).sum() for c in u])
        d = np.abs(k(S, u) - kz)
        res[str(S)] = dict(points=len(u), u_range=[20, 700], max_abs_diff=float(d.max()), median_abs_diff=float(np.median(d)), max_kz=float(kz.max()))
        print(f"S={S}: |k_primes - k_zeros| max {d.max():.2e}, median {np.median(d):.2e} over {len(u)} centres of [20, 700] (X = {X:.0e})")
    json.dump(dict(X=X, rows=res), open(os.path.join(here, f'prime_side_check_X{X:.0e}.json'), 'w'), indent=1)
