"""Minimal smoothed density by place, and contributions of the places along a fixed direction (calculation only).

Test space: K = 10 functions B_k(u) = (1 - (u/L)^2)^4 * cos or sin, on [-L, L], restricted to the kernel of the
two pole conditions (integral of B e^{-u/2} = 0 and of B e^{+u/2} = 0); Gram matrix G = integral of B B^T.
Archimedean form:
    W_inf = (1/2pi) * integral of |F^(r)|^2 (Re psi(1/4 + ir/2) - log pi) dr,
form of the place p:
    W_p = - sum over p^k < e^{2L} of 2 log p * p^{-k/2} * (1/2pi) * integral of |F^(r)|^2 cos(r k log p) dr.
"Minimal smoothed density" = smallest eigenvalue of W relative to G.

Re psi(1/4 + ir/2) is computed at every point of the r grid (step 0.02). psi is evaluated by a vectorised
asymptotic series (shift of 24, ten Bernoulli numbers); its deviation from mpmath is measured on the whole base
grid and written to the JSON. For comparison, the older method (psi computed at one point in 50, then linearly
interpolated) is also recorded.

Contributions of the places: the minimal direction of the total form is not numerically defined at L = 1.6
(two eigenvalues at rounding level, ~1e-16, then ~1e-11), so a decomposition by place along that direction
depends on noise. The contributions are therefore computed along a fixed, named direction: the lowest
eigenvector of the archimedean place alone at L = 1.6 (simple eigenvalue, gap 0.37 to the next one),
normalised so that v^T G v = 1. Checks written to the JSON: grid refinement, neighbouring L, perturbation of
the matrices.

Usage: python place_by_place_smoothed_density.py
Writes place_by_place_smoothed_density.json next to this script. Reads no input file.
"""
import json, math, sys, time
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
import numpy as np

HERE = Path(__file__).resolve().parent
JSON = HERE / 'place_by_place_smoothed_density.json'

# Bernoulli numbers B_2, B_4, ..., B_20
BER = [1 / 6, -1 / 30, 1 / 42, -1 / 30, 5 / 66, -691 / 2730, 7 / 6, -3617 / 510, 43867 / 798, -174611 / 330]


def digamma(z, N=24):
    """psi(z) for Re z > 0: psi(z) = psi(z + N) - sum_{k<N} 1/(z + k), then the asymptotic series in w = z + N."""
    z = np.asarray(z, complex); s = np.zeros_like(z)
    for k in range(N):
        s -= 1 / (z + k)
    w = z + N; w2 = w * w; t = np.log(w) - 1 / (2 * w); p = w2
    for k, b in enumerate(BER, 1):
        t -= b / (2 * k * p); p = p * w2
    return s + t


def vonmangoldt(N):
    """Von Mangoldt function Lambda(n) for n = 0..N."""
    LAM = np.zeros(N + 1)
    for p in range(2, N + 1):
        if all(p % d for d in range(2, int(p ** .5) + 1)):
            q = p
            while q <= N:
                LAM[q] = math.log(p); q *= p
    return LAM


def mats(Lsup, K=10, R=1000.0, dr=0.02, Nu=801, psi_step=1):
    """Matrices W_inf, W_p (per prime p) and G, projected on the kernel of the two pole conditions."""
    r = np.linspace(-R, R, int(round(2 * R / dr)) + 1); dr = r[1] - r[0]
    if psi_step == 1:
        ps = digamma(0.25 + 0.5j * r).real
    else:                                   # the older method, kept for comparison
        rc = r[::psi_step]; ps = np.interp(r, rc, digamma(0.25 + 0.5j * rc).real)
    u = np.linspace(-Lsup, Lsup, Nu); du = u[1] - u[0]; bump = (1 - (u / Lsup) ** 2) ** 4
    B = np.array([bump * np.cos(k * np.pi * u / (2 * Lsup)) if k % 2 == 0 else bump * np.sin((k + 1) * np.pi * u / (2 * Lsup)) for k in range(K)])
    Fh = np.zeros((len(r), K), complex); ch = max(1, int(4e6 // Nu))
    for c0 in range(0, len(r), ch):
        Fh[c0:c0 + ch] = np.exp(np.outer(r[c0:c0 + ch], u) * 1j) @ B.T * du
    H = lambda w: np.real((Fh * w[:, None]).T @ np.conj(Fh)) * dr
    a = (B * np.exp(-u / 2)).sum(1) * du; b = (B * np.exp(u / 2)).sum(1) * du
    Winf = H(ps) / (2 * np.pi) - H(np.ones_like(r)) / (2 * np.pi) * np.log(np.pi)
    LAM = vonmangoldt(int(math.exp(2 * Lsup)) + 1); Wp = {}
    for n in range(2, len(LAM)):
        if LAM[n] > 0 and math.log(n) < 2 * Lsup:
            p = int(round(math.exp(LAM[n])))
            Wp[p] = Wp.get(p, 0) - 2 * LAM[n] / math.sqrt(n) * H(np.cos(r * math.log(n))) / (2 * np.pi)
    _, _, vt = np.linalg.svd(np.vstack([a, b])); Nul = vt[2:].T
    P = lambda M: Nul.T @ ((M + M.T) / 2) @ Nul
    return dict(Winf=P(Winf), Wp={p: P(M) for p, M in Wp.items()}, G=P(B @ B.T * du), Nul=Nul)


def geig(M, G):
    """Eigenvalues of M relative to G, increasing; G-orthonormal eigenvectors as columns."""
    C = np.linalg.cholesky(G); Ci = np.linalg.inv(C)
    w, y = np.linalg.eigh(Ci @ ((M + M.T) / 2) @ Ci.T)
    return w, Ci.T @ y


def total(m):
    """Total form: archimedean place plus all finite places."""
    return m['Winf'] + sum(m['Wp'].values())


def places(m, v):
    """Contribution v^T W v of each place along the direction v."""
    c = {'∞': float(v @ m['Winf'] @ v)}
    for p, M in sorted(m['Wp'].items()):
        c[str(p)] = float(v @ M @ v)
    return c


def bars(c):
    """Grouped contributions: inf, 2, 3, 5, 7, 11, 13, then 17 to 23 summed together."""
    out = {k: c.get(k, 0.0) for k in ('∞', '2', '3', '5', '7', '11', '13')}
    out['17–23'] = sum(v for k, v in c.items() if k not in out)
    return out


LS_VOLUME = [0.30, 0.347, 0.45, 0.56, 0.70, 0.82, 0.98, 1.2]
GRIDS = {'base': dict(), 'Nu x2': dict(Nu=1601), 'dr / 2': dict(dr=0.01), 'R x2, Nu x2': dict(R=2000.0, Nu=1601)}
OLD_INTERP = 'old interpolation (1 point in 50)'


def compute():
    import mpmath as mp
    t0 = time.time(); out = {}
    # 1. psi: asymptotic series against mpmath, on the whole base grid
    r = np.linspace(-1000, 1000, 100001)
    mp.mp.dps = 20
    ref = np.array([float(mp.re(mp.digamma(mp.mpf(0.25) + 0.5j * mp.mpf(x)))) for x in r])
    out['psi'] = dict(method='vectorised asymptotic series, shift 24, ten Bernoulli terms',
                      points=len(r), max_dev_mpmath=float(np.max(np.abs(digamma(0.25 + 0.5j * r).real - ref))))
    print('psi', out['psi'], round(time.time() - t0), 's', flush=True)

    # 2. minimal smoothed density by place (archimedean alone, and total), on each grid; and the older interpolation
    vol = {}
    for name, kw in list(GRIDS.items()) + [(OLD_INTERP, dict(psi_step=50))]:
        inf, tot = [], []
        for L in LS_VOLUME:
            m = mats(L, **kw)
            inf.append(float(geig(m['Winf'], m['G'])[0][0])); tot.append(float(geig(total(m), m['G'])[0][0]))
        vol[name] = dict(inf=inf, total=tot)
        print('minimal smoothed density', name, ['%+.6f' % x for x in inf], ['%+.2e' % x for x in tot], round(time.time() - t0), 's', flush=True)
    base = vol['base']
    out['minimal_smoothed_density'] = dict(L=LS_VOLUME, inf=base['inf'], total=base['total'], grids=vol,
                                 max_dev_grids=dict(inf=max(abs(a - b) for g in vol if g in GRIDS for a, b in zip(vol[g]['inf'], base['inf'])),
                                                    total=max(abs(a - b) for g in vol if g in GRIDS for a, b in zip(vol[g]['total'], base['total']))),
                                 # values of the earlier version of the curve, computed with the older interpolation
                                 old_values=dict(inf=[0.853, 0.707, 0.446, 0.224, -0.003, -0.166, -0.352, -0.569],
                                                 total=[0.853, 0.707, 0.354, 0.027, -0.002, -0.004, -0.006, -0.012]))

    # 3. contributions of the places along a fixed direction, at L = 1.6
    m = mats(1.6); G = m['G']
    wt, Vt = geig(total(m), G); wi, Vi = geig(m['Winf'], G)
    v = Vi[:, 0]; v = v * np.sign(v[np.argmax(np.abs(v))])
    c = places(m, v)
    pc = dict(L=1.6, direction='lowest eigenvector of W_inf alone at L = 1.6, normalised v^T G v = 1',
              eigenvalues_W_inf=wi.tolist(), eigenvalues_total=wt.tolist(),
              contributions=c, bars=bars(c), cumulative=float(sum(c.values())),
              # values of the earlier version of the bars, computed with the older interpolation
              old_values=dict(zip(['∞', '2', '3', '5', '7', '11', '13', '17–23'], [-0.880, 0.388, 0.543, 0.340, -0.161, -0.194, -0.061, -0.001])))
    # 3a. the minimal direction of the total form: two eigenvalues at rounding level
    pc['total_minimal_direction'] = dict(
        note='not numerically defined: the two smallest eigenvalues are at rounding level; the decomposition depends on the vector chosen in that plane',
        vector_0=bars(places(m, Vt[:, 0])), vector_1=bars(places(m, Vt[:, 1])))
    rng = np.random.default_rng(0); pert = []
    for _ in range(5):
        E = rng.standard_normal(G.shape); E = (E + E.T) / 2 * 1e-13
        w2, V2 = geig(total(m) + E, G); pert.append(bars(places(m, V2[:, 0])))
    pc['total_minimal_direction']['perturbation_1e-13'] = pert
    # 3b. stability of the chosen direction: grids, neighbouring L, perturbation
    st = {}
    for name, kw in GRIDS.items():
        if name == 'base':
            continue
        mm = mats(1.6, **kw); vv = geig(mm['Winf'], mm['G'])[1][:, 0]
        cc = places(mm, vv); st['grid ' + name] = dict(bars=bars(cc), cumulative=float(sum(cc.values())))
    for L in (1.5, 1.55, 1.65, 1.7):
        mm = mats(L); ww, VV = geig(mm['Winf'], mm['G']); cc = places(mm, VV[:, 0])
        st['L = %g' % L] = dict(bars=bars(cc), cumulative=float(sum(cc.values())), spectral_gap=float(ww[1] - ww[0]))
    worst = 0.0
    for _ in range(5):
        E = rng.standard_normal(G.shape); E = (E + E.T) / 2 * 1e-6
        vv = geig(m['Winf'] + E, G)[1][:, 0]; cc = bars(places(m, vv))
        worst = max(worst, max(abs(cc[k] - pc['bars'][k]) for k in cc))
    st['perturbation 1e-6 of W_inf: max deviation of the bars'] = worst
    pc['stability'] = st
    pc['old_interpolation'] = (lambda mm: dict(bars=bars(places(mm, geig(mm['Winf'], mm['G'])[1][:, 0]))))(mats(1.6, psi_step=50))
    out['place_contributions'] = pc
    print('place contributions', {k: round(x, 4) for k, x in pc['bars'].items()}, 'cumulative %+.4f' % pc['cumulative'], round(time.time() - t0), 's', flush=True)
    JSON.write_text(json.dumps(out, indent=1, ensure_ascii=False), encoding='utf-8')
    return out


if __name__ == '__main__':
    compute()
