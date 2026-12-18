"""Tests B to G of the exact-weight lemma, double precision; no certificate. Writes weights_test.json."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, math
from pathlib import Path
import numpy as np
from window_shared import H, Efn, Dfn
HERE = Path(__file__).parent; rng = np.random.default_rng(20261104); out = {}
T = H + 20.; E = Efn(T); D = Dfn(T)


def w_table(S, Y, nd=4001):
    d = np.linspace(0, .5, nd)[:, None]
    f = np.exp((d * d - Y * Y) / S ** 2) * np.cos(2 * Y * d / S ** 2)
    return np.maximum(f.max(axis=0), 0), d[f.argmax(axis=0), 0]


def env_hat(S, dy=1 / 2048, Ymax=8.):
    Y = np.arange(0, Ymax + dy / 2, dy); w, ds = w_table(S, Y)
    hat = np.maximum.accumulate(w[::-1])[::-1]
    # upper sum
    integ = np.concatenate([np.cumsum((hat[:-1] * dy)[::-1])[::-1], [0.]])
    return Y, w, hat, integ, ds


def Phat(g, t, tab):
    Y, w, hat, integ, _ = tab
    return sum((2 * E + 1) * np.interp(y, Y, hat) + D * np.interp(y, Y, integ) for y in (g - t, g + t))


def Phi_art(y, S):
    return (2 * E + 1) * math.exp((.25 - y * y) / S ** 2) + D * math.exp(1 / (4 * S * S)) * S * math.sqrt(math.pi) / 2 * math.erfc(y / S)


def f(y, d, S):
    return np.exp((d * d - y * y) / S ** 2) * np.cos(2 * y * d / S ** 2)


def exact_w(y, S):
    """Hand formula of the lemma: d = 0, interior critical point of lobes k >= 1 (tan v = d/y), boundary d = 1/2."""
    best = math.exp(-y * y / S ** 2) if y >= S / math.sqrt(2) else None
    v12 = y / S ** 2; k = 1
    while (4 * k - 1) * math.pi / 2 < v12 + 1e-15:   # lobe k opens when v(1/2) passes 2 pi k - pi/2
        lo, hi = (2 * math.pi * k) * S ** 2 / (2 * y), min(.5, (2 * math.pi * k + math.pi / 2) * S ** 2 / (2 * y))
        # g(d) = v(d) - 2 pi k - arctan(d/y); interior if g changes sign on [lo, 1/2]
        G = lambda d: 2 * y * d / S ** 2 - 2 * math.pi * k - math.atan(d / y)
        val = None
        if G(.5) >= 0 and G(lo) <= 0:
            a, b = lo, min(.5, hi)
            for _ in range(70):
                m = (a + b) / 2
                a, b = (m, b) if G(m) < 0 else (a, m)
            val = float(f(y, a, S))
        else:
            val = float(f(y, .5, S))
        val = max(val, 0.); best = max(best, val) if best is not None else val; k += 1
    return best


# B. hand formula against the numerical sup
rows = []
for S in (.30, .35, .38, .45, .57):
    ys = np.linspace(S / math.sqrt(2), 3.5, 200); num, _ = w_table(S, ys, nd=200001)
    hand = np.array([exact_w(float(y), S) for y in ys]); yL = 3 * math.pi * S * S / 2
    rows.append(dict(S=S, y_L=yL, max_dev=float(np.abs(num - hand).max()), sup_d0_below_yL=bool(np.all(np.abs(num[ys <= yL] - np.exp(-ys[ys <= yL] ** 2 / S ** 2)) < 1e-12))))
    print('B', rows[-1], flush=True)
out['B'] = rows
# lobe peak and crossing
tb = []
for S in (.30, .35, .38, .45, .57):
    Y, w, hat, integ, ds = env_hat(S); g_ = np.exp(-Y * Y / S ** 2)
    i = np.flatnonzero((hat > g_ * (1 + 1e-9)) & (Y >= S / math.sqrt(2)))
    yc = float(Y[i[0]]) if len(i) else None
    tb.append(dict(S=S, y_L=3 * math.pi * S * S / 2, y_sup_lobe=None if yc is None else float(Y[np.argmax(w[Y >= yc]) + np.searchsorted(Y, yc)]), y_c=yc, Lambda_star=float(np.max(w[Y >= 3 * math.pi * S * S / 2])), article_a_yc=None if yc is None else math.exp((.25 - yc ** 2) / S ** 2)))
    print('lobe', tb[-1], flush=True)
out['lobes'] = tb

# C, F. extreme world
rows = []; violF = 0; ncas = 0
for S, t in ((.38, .28), (.35, .226), (.32, .2265625), (.56, .36), (.44, .40), (.5733, .3555)):
    tab = env_hat(S); Y = tab[0]; gauss = np.exp(-Y * Y / S ** 2); h0 = np.maximum.accumulate(gauss[::-1])[::-1]; I0 = np.concatenate([np.cumsum((h0[:-1] * (Y[1] - Y[0]))[::-1])[::-1], [0.]])
    for g in (t + S / math.sqrt(2), .7, .85, .9, 1., 1.1, 1.3, 1.42, 1.6, 2.):
        if g <= t + S / math.sqrt(2) - 1e-9:
            continue
        n0 = int(2 * E + 1); ys = np.concatenate([np.full(n0, g), g + np.arange(1, 4000) / D])
        ds = np.linspace(0, .49999, 4001)[:, None]
        W = (f(ys - t, ds, S) + f(ys + t, ds, S))
        v = float(W.max(axis=0).clip(0).sum())      # both sides: 2 sides x (1/2 of the sum of two centres) per zero
        ph = float(Phat(g, t, tab)); art = Phi_art(g - t, S) + Phi_art(g + t, S)
        naive = sum((2 * E + 1) * np.interp(y, Y, h0) + D * np.interp(y, Y, I0) for y in (g - t, g + t))
        ncas += 1; violF += int(v > naive)
        rows.append(dict(S=S, t=t, g=g, world=v, P_hat=ph, article=art, d0_alone=float(naive), violated=bool(v > ph), ratio=v / ph, d0_violated=bool(v > naive), article_ge=bool(art >= ph * (1 - 1e-9))))
out['C'] = rows
print('C', 'cases', len(rows), 'violations', sum(r['violated'] for r in rows), 'max ratio', max(r['ratio'] for r in rows), 'article>=Phat everywhere', all(r['article_ge'] for r in rows), flush=True)
print('F', 'bound d=0 violated', violF, 'out of', ncas, flush=True)
out['F'] = dict(violated=violF, cases=ncas)

# D, E. planted worlds on the real zeros
z = np.load(HERE.parent / 'data' / 'zeros.npz')['zeros_minus_H']; iw = np.flatnonzero((z >= 0) & (z <= 10)); rowsD = []; rowsE = []
for S, t in ((.38, .28), (.35, .226), (.56, .36), (.32, .2265625)):
    tab = env_hat(S); ds = np.linspace(0, .49999, 2001)[:, None]
    for g in (.7, .9, 1.1, 1.4, 1.8):
        if g <= t:
            continue
        ph = float(Phat(g, t, tab))
        for i in iw[::3]:
            x1 = z[i]; far = z[np.abs(z - x1) >= g]; y = far - x1
            # E. the real zeros
            real = .5 * (np.exp(-(y - t) ** 2 / S ** 2).sum() + np.exp(-(y + t) ** 2 / S ** 2).sum())
            rowsE.append(real / ph)
            # D. each neighbour moved off the line: random, or at the d maximising its weight
            for mode in ('random', 'adverse'):
                ay = np.abs(y)
                if mode == 'random':
                    d = rng.uniform(0, .5, len(y))
                else:
                    W = f(ay - t, ds, S) + f(ay + t, ds, S); d = ds[W.argmax(axis=0), 0]
                sm = .5 * ((f(ay - t, d, S) + f(ay + t, d, S)).sum())
                for dlt in (0., .2, .49):
                    pair = 2 * math.exp((dlt ** 2 - t * t) / S ** 2) * math.cos(2 * t * dlt / S ** 2)
                    rowsD.append(dict(S=S, t=t, g=g, mode=mode, delta=dlt, kbar=pair + float(sm), bound=pair + ph, violated=bool(pair + sm > pair + ph)))
out['D'] = dict(cases=len(rowsD), violations=sum(r['violated'] for r in rowsD), ratio_max=max((r['kbar'] - (r['bound'] - float(0))) for r in rowsD))
out['E'] = dict(cases=len(rowsE), ratio_max=float(max(rowsE)))
print('D', out['D'], 'E', out['E'], flush=True)

# G. the pilot's order, termwise against joint envelope, with the pilot's m (sum form, mean = m/2)
rows = []
for name, S, t, m, ref in (('H pincer', .56, .36, 1.809, 1.2985), ('window pincer', .38, .28, 2.22, .895), ('window 0.49', .32, .2265625, 12.609, .534)):
    tab = env_hat(S); gr = np.arange(t + 1e-3, 4, 1 / 1024)
    P = np.array([Phat(float(g), t, tab) for g in gr]); i = np.flatnonzero(P < m / 2)
    gt = float(gr[i[0]])
    # joint envelope as in the pilot
    Y = tab[0]; ds = np.linspace(0, .49999, 2001)[:, None]; J = np.maximum((f(Y - t, ds, S) + f(Y + t, ds, S)).max(axis=0), 0)
    he = np.maximum.accumulate(J[::-1])[::-1]; ie = np.concatenate([np.cumsum((he[:-1] * (Y[1] - Y[0]))[::-1])[::-1], [0.]]); ot = 2 * ((2 * E + 1) * he + D * ie); gj = float(Y[np.flatnonzero((ot < m) & (Y > t))[0]])
    rows.append(dict(case=name, S=S, t=t, pilot=ref, joint_here=gj, termwise=gt, loss=gt - gj, article=None))
    print('G', rows[-1], flush=True)
out['G'] = rows
(HERE / 'weights_test.json').write_text(json.dumps(out, indent=1), encoding='utf-8')
print('END', flush=True)
