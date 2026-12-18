"""For g0 on x1 >= H: minimum of g with the absolute sum B-tilde, pattern search with dyadic steps. Double precision pilot; decides nothing.
Usage: opt_g0.py X S0 t0 name"""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, math, sys, time
from pathlib import Path
import numpy as np
from window_shared import phases, tail0, H, Efn, Dfn, U_grid
HERE = Path(__file__).parent
X = int(float(sys.argv[1])); S = float(sys.argv[2]); t = float(sys.argv[3]); name = sys.argv[4]
n, L, Lam, ph, rad = phases(X); rs = Lam / np.sqrt(n.astype(float)); psi = float(Lam.sum()) * (1 - 1e-12)
del n, Lam, ph
T0 = time.time(); Y = 4; A0 = math.log(H / (2 * math.pi)); nev = 0


def Phi(y, S, T):
    return (2 * Efn(T) + 1) * math.exp((.25 - y * y) / (S * S)) + Dfn(T) * math.exp(1 / (4 * S * S)) * S * math.sqrt(math.pi) / 2 * math.erfc(y / S)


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


def g_of(S, t):
    global nev
    if S <= 0 or t <= 0:
        return math.inf
    nev += 1
    B = float((rs * np.exp(-(S * L) ** 2 / 4) * np.abs(np.cos(t * L))).sum()) + tail0(S, X, psi)
    ex = S / (2 * math.sqrt(math.pi)) * (A0 - 2 * B) - U(S, t); T = H + t + Y
    f = lambda g: ex - Phi(g - t, S, T) - Phi(g + t, S, T)
    lo, hi = t + 1e-9, 14.
    if f(hi) <= 0:
        return math.inf
    for _ in range(60):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if f(m) > 0 else (m, hi)
    return hi


g = g_of(S, t); h = 2.0 ** -7; log = []
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
while h >= 2.0 ** -26:
    moved = False; gain = 0.
    for a, b in DIRS:
        x = g_of(S + a * h, t + b * h)
        if x < g:
            gain = g - x; g, S, t = x, S + a * h, t + b * h; moved = True; break
    log.append(dict(h=h, g=g, S=S, t=t, gain=gain, moved=moved))
    if not moved:
        print('h', h, 'S', S, 't', t, 'g', g, 'evals', nev, round(time.time() - T0), flush=True)
        h /= 2
    (HERE / f'opt_g0_{name}.json').write_text(json.dumps(dict(S=S, t=t, g=g, h=h, log=log), indent=0), encoding='utf-8')
print('END', S, t, g, 'evals', nev, round(time.time() - T0), flush=True)
