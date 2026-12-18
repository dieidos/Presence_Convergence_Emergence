"""Descent on (S, t) with the exact-weight envelope, a = 0. Double precision pilot; decides nothing.
Usage: opt_weights.py w|z S0 t0 name"""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, math, sys, time
from pathlib import Path
import numpy as np
from window_shared import phases, tail0, H, Efn, Dfn
HERE = Path(__file__).parent
MODE = sys.argv[1]; S = float(sys.argv[2]); t = float(sys.argv[3]); name = sys.argv[4]; X = 10 ** 8
n, L, Lam, ph, rad = phases(X); rs = Lam / np.sqrt(n.astype(float)); psi = float(Lam.sum()) * (1 - 1e-12)
del n, Lam
T0 = time.time(); A0 = math.log(H / (2 * math.pi)); nev = 0; Y_ = 3 if MODE == 'w' else 4


def envelope(S):
    """Tables on [0, Ym]: hat(y) non-increasing, integral. Gaussian below y_L, lobes above."""
    dy = 1 / 2048; yL = 3 * math.pi * S * S / 2; Ym = max(3., yL + 1.5)
    Y = np.arange(0, Ym + dy / 2, dy); w = np.exp(-Y * Y / S ** 2); i = np.searchsorted(Y, yL)
    d = np.linspace(0, .5, 1001)[:, None]; yy = Y[i:]
    f = np.exp((d * d - yy * yy) / S ** 2) * np.cos(2 * yy * d / S ** 2)
    w[i:] = np.maximum(w[i:], f.max(axis=0))
    hat = np.maximum.accumulate(w[::-1])[::-1]
    # keep the Gaussian exact where it dominates: integral by the trapezoid in the pilot
    integ = np.concatenate([np.cumsum(((hat[1:] + hat[:-1]) / 2 * dy)[::-1])[::-1], [0.]])
    return Y, hat, integ


def Phat(g, t, tab, T):
    Y, hat, integ = tab; E = Efn(T); D = Dfn(T); tot = 0.
    for y in (g - t, g + t):
        h = math.exp(-y * y / S_cur ** 2)
        tot += (2 * E + 1) * max(h, float(np.interp(y, Y, hat))) + D * float(np.interp(y, Y, integ))
    return tot


def U(S, t):
    d = np.linspace(0, .5, 2001); v = 2 * np.exp((d * d - t * t) / (S * S)) * np.cos(2 * t * d / (S * S)); i = int(v.argmax()); x = float(d[i])
    F = lambda y: 2 * math.exp((y * y - t * t) / (S * S)) * math.cos(2 * t * y / (S * S))
    if 0 < i < 2000:
        h = 1e-5
        for _ in range(4):
            f1 = (F(x + h) - F(x - h)) / (2 * h); f2 = (F(x + h) - 2 * F(x) + F(x - h)) / (h * h)
            if f2 < 0:
                x = x - f1 / f2
    return F(x)


maxima = None


def init_maxima(S, t):
    global maxima
    w = rs * np.exp(-(S * L) ** 2 / 4) * np.cos(t * L); gr = np.arange(0, 10 + 1 / 128, 1 / 64); v = np.array([w @ np.cos(ph + x * L) for x in gr])
    idx = [i for i in range(len(gr)) if (i == 0 or v[i] >= v[i - 1]) and (i == len(gr) - 1 or v[i] >= v[i + 1])]
    idx = sorted(idx, key=lambda i: -v[i])[:6]; maxima = [float(gr[i]) for i in idx]
    print('maxima', [(round(float(gr[i]), 3), round(float(v[i]), 4)) for i in idx], flush=True)


def head(S, t):
    w = rs * np.exp(-(S * L) ** 2 / 4)
    if MODE == 'z':
        return float((w * np.abs(np.cos(t * L))).sum()), None
    w = w * np.cos(t * L); wl = w * L; wll = wl * L; new = []
    for x in maxima:
        for _ in range(2):
            c = ph + x * L; f1 = -(wl @ np.sin(c)); f2 = -(wll @ np.cos(c))
            if f2 < 0:
                x = min(10., max(0., x - f1 / f2))
        new.append((float(w @ np.cos(ph + x * L)), x))
    new.sort(reverse=True)
    return new[0][0], new


S_cur = S; cache = {}


def g_of(S, t):
    global nev, S_cur
    if S <= .1 or t <= 0:
        return math.inf, None
    nev += 1; q, st = head(S, t); S_cur = S; T = H + (10 if MODE == 'w' else 0) + t + Y_
    tab = cache.get(S)
    if tab is None:
        cache.clear(); tab = cache[S] = envelope(S)
    ex = S / (2 * math.sqrt(math.pi)) * (A0 - 2 * (q + tail0(S, X, psi))) - U(S, t)
    lo, hi = t + 1e-9, 2.9
    if Phat(hi, t, tab, T) >= ex:
        return math.inf, st
    for _ in range(50):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if Phat(m, t, tab, T) < ex else (m, hi)
    return hi, st


if MODE == 'w':
    init_maxima(S, t)
g, st = g_of(S, t); h = 2.0 ** -7; log = []
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
print('start', S, t, g, flush=True)
while h >= 2.0 ** -26:
    moved = False; gain = 0.
    for a, b in DIRS:
        x, sx = g_of(S + a * h, t + b * h)
        if x < g:
            gain = g - x; g, S, t = x, S + a * h, t + b * h; moved = True
            if sx is not None:
                maxima[:] = [y for _, y in sx]
            break
    log.append(dict(h=h, g=g, S=S, t=t, gain=gain, moved=moved))
    if not moved:
        print('h', h, 'S', S, 't', t, 'g', g, 'evals', nev, round(time.time() - T0), flush=True)
        h /= 2
    (HERE / f'opt_weights_{name}.json').write_text(json.dumps(dict(S=S, t=t, g=g, h=h, log=log), indent=0), encoding='utf-8')
print('END', S, t, g, 'evals', nev, round(time.time() - T0), flush=True)
