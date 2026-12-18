"""Explicit-formula detection threshold, recomputed with the digamma function psi evaluated directly.

Quantity studied: a "detection threshold" delta* = sqrt(noise / c), which decreases with the power k of the test function.
  noise = max |W_primes - W_zeros| / scale,   scale = max |eigenvalue of W_zeros|,
  c     = |lambda_min(W_zeros + E)| / scale / 1e-4,
where E is the contribution of a fictitious quadruplet of zeros +-t0 +- i*delta, delta = 0.01.

Two settings (same matrices, heights, powers k and grids as the original computations):
  - field T6: t0 = 30.5, 55, 100.5; k = 1, 2, 4, 8; S = 2/sqrt(k); centres t0 - 5 ... t0 + 5 in steps of S/2;
    grid in r with step 0.01 on [-900, 900];
  - field window_50_60: window [50, 60], same S; grid with step 0.005 on [-200, 200].
In both, c = |lambda_min(W_zeros + E)| / scale / 1e-4.
Primes and prime powers up to X = 10^6. Re psi(1/4 + i r/2) is computed at every grid point
(vectorised asymptotic series, deviation from mpmath about 4e-15). The former computation, which sampled psi at
one grid point in 4 (T6) or one in 20 (window [50, 60]) and interpolated linearly, is redone for reference; it
reproduces the previously published values. Truncation check: the same computation with X = 10^7.
The archimedean integral is restricted to |r - m| <= 14 S (remainder < e^{-196}).

Inputs (same folder): T46.json (previously published T6 values), window_50_60.json (previously published values for
the window [50, 60]); ../../../data/gammas.npy (ordinates of the zeta zeros).
Output: explicit_formula_threshold.json, next to this script.

usage: python explicit_formula_threshold.py
"""
import json, math, sys, time
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
JSON = HERE / 'explicit_formula_threshold.json'
GAM = HERE.parent.parent.parent / 'data' / 'gammas.npy'

# Bernoulli numbers B_2, B_4, ..., B_20
BER = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330]


def digamma(z, N=24):
    """psi(z), Re z > 0: psi(z) = psi(z + N) - sum_{k<N} 1/(z + k), then the asymptotic series."""
    z = np.asarray(z, complex); s = np.zeros_like(z)
    for k in range(N):
        s -= 1 / (z + k)
    w = z + N; w2 = w * w; t = np.log(w) - 1 / (2 * w); p = w2
    for k, b in enumerate(BER, 1):
        t -= b / (2 * k * p); p = p * w2
    return s + t


def rpsi(r):
    """Re psi(1/4 + i r/2)."""
    return digamma(0.25 + 0.5j * r).real


def prime_powers(X):
    """Prime powers n <= X, sorted, with the von Mangoldt weights Lambda(n) = log p."""
    sv = np.ones(X + 1, bool); sv[:2] = False
    for i in range(2, int(X ** .5) + 1):
        if sv[i]:
            sv[i * i::i] = False
    n, lam = [], []
    for p in np.nonzero(sv)[0]:
        v = int(p)
        while v <= X:
            n.append(v); lam.append(math.log(p)); v *= int(p)
    n = np.array(n, float); o = np.argsort(n)
    return n[o], np.array(lam)[o]


def Fv(z, C, S):
    """Even Gaussian test functions centred at +-C, width S, evaluated at z."""
    return np.exp(-(z - C) ** 2 / (2 * S * S)) + np.exp(-(z + C) ** 2 / (2 * S * S))


def W_zeros(G, C, S, extra=()):
    """Zeros side of the explicit formula (Gram matrix over the zero ordinates G), plus optional extra zeros."""
    W = sum(2 * np.real(np.outer(Fv(g, C, S), Fv(g, C, S))) for g in G)
    for z in extra:
        W = W + np.real(np.outer(Fv(z, C, S), Fv(z, C, S)))
    return W


def fake(t0, d):
    """Fictitious quadruplet +-t0 +- i*d."""
    return [complex(sg * t0, sd * d) for sg in (1, -1) for sd in (1, -1)]


def W_primes(C, S, r, ps, QN, LN):
    """Primes side of the explicit formula, term by term: pole terms, archimedean integral over the grid r
    (with Re psi values ps), log(pi) term and the sum over prime powers QN with weights LN."""
    LQ = np.log(QN); wn = LN / np.sqrt(QN) * np.exp(-(S * LQ) ** 2 / 4); cache = {}
    def pair(a, b):
        A = np.exp(-(a - b) ** 2 / (4 * S * S)); m = (a + b) / 2
        g0 = A * S / (2 * np.sqrt(np.pi)); hpi = 2 * np.real(np.exp(-((0.5j - m) / S) ** 2))
        key = round(m, 10)
        if key not in cache:
            lo = np.searchsorted(r, m - 14 * S); hi = np.searchsorted(r, m + 14 * S)
            arch = np.trapezoid(np.exp(-((r[lo:hi] - m) / S) ** 2) * ps[lo:hi], r[lo:hi]) / (2 * np.pi)
            cache[key] = (arch, float(np.sum(wn * np.cos(m * LQ))))
        arch, prim = cache[key]
        return A * (hpi + arch) - g0 * np.log(np.pi) - 2 * g0 * prim
    k = len(C); W = np.zeros((k, k))
    for i in range(k):
        for j in range(i, k):
            W[i, j] = W[j, i] = sum(pair(a, b) for a in (C[i], -C[i]) for b in (C[j], -C[j]))
    return W


def case(G, C, S, t0, r, step, P6, P7, c_mode):
    """One (height, k) case: noise with directly evaluated psi, with interpolated psi (one point in `step`), and with X = 10^7;
    response c of lambda_min to the quadruplet; thresholds sqrt(noise / c)."""
    ex = rpsi(r); it = np.interp(r, r[::step], ex[::step])
    Wz = W_zeros(G, C, S); sc = float(np.abs(np.linalg.eigvalsh(Wz)).max())
    We, Wi, W7 = W_primes(C, S, r, ex, *P6), W_primes(C, S, r, it, *P6), W_primes(C, S, r, ex, *P7)
    E = W_zeros(G, C, S, fake(t0, 0.01)) - Wz
    lmin = np.linalg.eigvalsh(E if c_mode == 'E' else Wz + E).min() / sc
    c = abs(lmin) / 1e-4
    nz = lambda W: float(np.abs(W - Wz).max() / sc)
    out = dict(S=S, centres=len(C), scale=sc, c=c,
               noise_psi_exact=nz(We), noise_psi_interpolated=nz(Wi), noise_psi_exact_X1e7=nz(W7),
               truncation_X=float(np.abs(We - W7).max() / sc))
    for key in ('psi_exact', 'psi_interpolated', 'psi_exact_X1e7'):
        out['threshold_' + key] = math.sqrt(out['noise_' + key] / c)
    return out


def compute():
    import mpmath as mp
    t0 = time.time(); G = np.load(GAM); res = {}
    mp.mp.dps = 20
    rr = np.linspace(-900, 900, 3601)
    ref = np.array([float(mp.re(mp.digamma(mp.mpf(0.25) + 0.5j * mp.mpf(x)))) for x in rr])
    res['psi'] = dict(method='vectorised asymptotic series, shift 24, ten Bernoulli terms',
                      points=len(rr), max_dev_mpmath=float(np.abs(rpsi(rr) - ref).max()))
    P6, P7 = prime_powers(10 ** 6), prime_powers(10 ** 7)
    res['machine_epsilon'] = float(np.finfo(float).eps)
    print('psi', res['psi'], round(time.time() - t0), 's', flush=True)
    # T6: three heights, grid step 0.01
    r = np.arange(-900, 900, 0.01); old = json.load(open(HERE / 'T46.json'))['T6']; T6 = {}
    for h in (30.5, 55, 100.5):
        row = {}
        for k in (1, 2, 4, 8):
            S = 2 / math.sqrt(k); C = np.arange(h - 5, h + 5.01, S / 2)
            o = case(G, C, S, h, r, 4, P6, P7, 'W'); o['published'] = old[str(h)][str(k)]; row[str(k)] = o
            print('T6', h, k, {q: '%.3e' % v for q, v in o.items() if q.startswith(('noise', 'threshold', 'trunc'))}, round(time.time() - t0), 's', flush=True)
        T6[str(h)] = row
    res['T6'] = dict(source='measure_delta_squared_law.py, grid step 0.01; the former computation sampled psi at one grid point in 4', heights=T6)
    # window [50, 60], height 55, grid step 0.005
    r = np.arange(-200, 200, 0.005); old = json.load(open(HERE / 'window_50_60.json', encoding='utf-8')); D = {}
    for row in old['rows']:
        k = int(row[0]); S = 2 / math.sqrt(k); C = np.arange(50, 60.01, S / 2)
        o = case(G, C, S, 55, r, 20, P6, P7, 'W'); o['published'] = dict(noise=row[2], threshold=old['threshold'][str(k)]); D[str(k)] = o
        print('window_50_60', k, {q: '%.3e' % v for q, v in o.items() if q.startswith(('noise', 'threshold', 'trunc'))}, round(time.time() - t0), 's', flush=True)
    res['window_50_60'] = dict(source='deligne_b.py, window [50, 60], grid step 0.005; the former computation sampled psi at one grid point in 20', k=D,
                               threshold_factor_k1_over_k8=dict(published=old['factor'], psi_exact=D['1']['threshold_psi_exact'] / D['8']['threshold_psi_exact']))
    res['reading'] = ("With directly evaluated psi, the primes side matches the zeros side up to floating-point rounding for k <= 4 (noise ~1e-15); "
                      "for k = 8 (S = 0.707), the gap is the truncation of the primes at X = 10^6 (~1e-10), and it drops to rounding with X = 10^7. "
                      "The previously published noise (1e-8 to 1e-9, nearly constant in k) was the interpolation error of psi. "
                      "The threshold sqrt(noise/c) relates this precision to the response c of lambda_min to the quadruplet (zeros side): it is a limit "
                      "of the computation (rounding, truncation), not an effect of the primes or of the powers. With directly evaluated psi it is 10^3 to 10^4 times "
                      "lower than in the former computation for k <= 4, and it rises again at k = 8 (truncation X).")
    res['duration_s'] = round(time.time() - t0)
    JSON.write_text(json.dumps(res, indent=1, ensure_ascii=False), encoding='utf-8')
    return res


if __name__ == '__main__':
    compute()
