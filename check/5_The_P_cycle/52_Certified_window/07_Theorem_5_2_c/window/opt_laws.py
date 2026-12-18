"""Minimum of g on (S, t) for a = 0, by pattern search with dyadic steps. Double precision pilot; decides nothing.
Usage: opt_laws.py X S0 t0 a name. Local maxima of Q found on a grid at the start, then followed by Newton."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, math, sys, time
from pathlib import Path
import numpy as np
from window_shared import phases, tail0, H, Efn, Dfn
HERE = Path(__file__).parent
X = int(float(sys.argv[1])); S0 = float(sys.argv[2]); t0_ = float(sys.argv[3]); a = float(sys.argv[4]); name = sys.argv[5]
n, L, Lam, ph, rad = phases(X); rs = Lam / np.sqrt(n.astype(float)); psi = float(Lam.sum()) * (1 - 1e-12)
del n, Lam
T0_ = time.time(); nev = 0
Y = 3
A0 = math.log((H - 6 * .35) / (2 * math.pi))


def Phi(y, S, T):
    return (2 * Efn(T) + 1) * math.exp((.25 - y * y) / (S * S)) + Dfn(T) * math.exp(1 / (4 * S * S)) * S * math.sqrt(math.pi) / 2 * math.erfc(y / S)


def Ud(S, t):
    # Newton from the best of a grid: double value only used to steer
    d = np.linspace(a, .5, 2001); v = 2 * np.exp((d * d - t * t) / (S * S)) * np.cos(2 * t * d / (S * S)); i = int(v.argmax()); x = float(d[i])
    if i == 0 or i == len(d) - 1:
        return float(v[i])
    h = 1e-5
    for _ in range(4):
        F = lambda y: 2 * math.exp((y * y - t * t) / (S * S)) * math.cos(2 * t * y / (S * S))
        f1 = (F(x + h) - F(x - h)) / (2 * h); f2 = (F(x + h) - 2 * F(x) + F(x - h)) / (h * h)
        if f2 < 0:
            x = min(.5, max(a, x - f1 / f2))
    return 2 * math.exp((x * x - t * t) / (S * S)) * math.cos(2 * t * x / (S * S))


def weights(S, t):
    return rs * np.exp(-(S * L) ** 2 / 4) * np.cos(t * L)


maxima = None


def init_maxima(S, t):
    global maxima
    w = weights(S, t); gr = np.arange(0, 10 + 1 / 128, 1 / 64); v = np.array([w @ np.cos(ph + x * L) for x in gr])
    idx = [i for i in range(len(gr)) if (i == 0 or v[i] >= v[i - 1]) and (i == len(gr) - 1 or v[i] >= v[i + 1])]
    idx = sorted(idx, key=lambda i: -v[i])[:6]; maxima = [float(gr[i]) for i in idx]
    print('maxima', [(round(float(gr[i]), 3), round(float(v[i]), 4)) for i in idx], flush=True)


def supQ(S, t, newton=2):
    global nev
    w = weights(S, t); wl = w * L; wll = wl * L; best = -9.; new = []
    for x in maxima:
        val = None
        for _ in range(newton):
            c = ph + x * L; s_ = np.sin(c); cs = np.cos(c)
            f1 = -(wl @ s_); f2 = -(wll @ cs)
            if f2 < 0:
                x = min(10., max(0., x - f1 / f2))
        val = float(w @ np.cos(ph + x * L)); new.append((val, x)); best = max(best, val); nev += 1
    new.sort(reverse=True)
    return best, new


def g_of(S, t):
    if t <= 0 or S <= 0:
        return math.inf, None
    q, st = supQ(S, t); T = H + 10 + t + Y; Qb = q + tail0(S, X, psi)
    ex = S / (2 * math.sqrt(math.pi)) * (A0 - 2 * Qb) - Ud(S, t)
    f = lambda g: ex - Phi(g - t, S, T) - Phi(g + t, S, T)
    lo, hi = t + 1e-9, 14.
    if f(hi) <= 0:
        return math.inf, st
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if f(m) > 0 else (m, hi)
    return hi, st


S, t = S0, t0_
init_maxima(S, t)
g, st = g_of(S, t); hS = ht = 2.0 ** -7; log = []
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
while max(hS, ht) >= 2.0 ** -26:
    moved = False; gain = 0.
    for dS, dt in DIRS:
        gx, sx = g_of(S + dS * hS, t + dt * ht)
        if gx < g:
            gain = g - gx; g, S, t = gx, S + dS * hS, t + dt * ht; maxima[:] = [x for _, x in sx]; moved = True; break
    log.append(dict(h=hS, g=g, S=S, t=t, gain=gain, moved=moved))
    if not moved:
        print('h', hS, 'S', S, 't', t, 'g', g, 'active maxima', [(round(v, 6), round(x, 4)) for v, x in (sx or [])[:3]], 'evals', nev, round(time.time() - T0_), flush=True)
        hS /= 2; ht /= 2
    (HERE / f'opt_laws_{name}.json').write_text(json.dumps(dict(S=S, t=t, g=g, h=hS, log=log), indent=0), encoding='utf-8')
print('END', S, t, g, 'evals', nev, round(time.time() - T0_), flush=True)
