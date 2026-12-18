"""Point 2, pilot in double precision, decides nothing. Clause (a), sum at two centres, fine bracket, Erdos, X = 10^8; weight Phi or exact (exact-weight lemma).
  pilot_main.py table               -> table_Bt.npz: B-tilde(S, t) head on a grid (shared by all the cases)
  pilot_main.py case T a weight     -> case_T_a_weight.json: (i) S = S_0(T), centre alone, full B, t free; (ii) S and t free, B-tilde
T in {H, 1e20, 1e100, 1e300}, a the lower deviation of the cell [a, 1/2), weight in {phi, hat}.
Numbers of the pilot: step 1/2048 in y, 1001 deviations, grid S 0.01, t 1/64. Declared; none enters a certificate."""
import json, math, sys, time
from pathlib import Path
import numpy as np
sys.path.insert(1, str(Path(__file__).resolve().parent.parent / 'window'))  # window_shared
HERE = Path(__file__).parent; X = 10 ** 8; H = 3000175332800; KAPPA = 6
AP = 0.5772156649015329 + math.pi / 2 + 3 * math.log(2)
TH = math.log(4) * (1 + math.log2(X) / math.sqrt(X)); LX = math.log(X)
SG = np.round(np.arange(.14, .66, .01), 2); TG = np.arange(1, 90) / 64


def load():
    # the prime powers n <= X, primes then powers p^k (k >= 2) by increasing p: the same arrays as zone_aligne.lambda_terms
    from window_shared import lambda_terms
    n, p = lambda_terms(X); L = np.log(n.astype(float)); lam = np.log(p.astype(float))
    return L, lam / np.sqrt(n.astype(float)), float(lam.sum()) * (1 - 1e-12)


def tail(S, psi):
    f = X ** -.5 * math.exp(-(S * LX) ** 2 / 4); I = math.exp(1 / (4 * S * S)) * math.sqrt(math.pi) / S * math.erfc(S / 2 * (LX - 1 / S ** 2))
    return -psi * f + TH * (X * f + I)


def logT(name): return math.log(H) if name == 'H' else int(name[2:]) * math.log(10)


def A_k(lt, t, S):
    if lt < 60:
        x = math.exp(lt) - t - KAPPA * S; lx = math.log(x); i = 1 / x
    else:
        lx = lt; i = 0.
    return lx - math.log(2 * math.pi) - i - (lx - math.log(2) - i + AP + 1) * math.erfc(KAPPA)


def env(S):
    dy = 1 / 2048; yL = 3 * math.pi * S * S / 2; Ym = max(4., yL + 2.); Y = np.arange(0, Ym + dy / 2, dy); w = np.exp(-Y * Y / S ** 2); i = np.searchsorted(Y, yL)
    d = np.linspace(0, .5, 1001)[:, None]; yy = Y[i:]
    w[i:] = np.maximum(w[i:], (np.exp((d * d - yy * yy) / S ** 2) * np.cos(2 * yy * d / S ** 2)).max(axis=0))
    h = np.maximum.accumulate(w[::-1])[::-1]
    return Y, h, np.concatenate([np.cumsum(((h[1:] + h[:-1]) / 2 * dy)[::-1])[::-1], [0.]])


def Phi_(y, S): return math.exp((.25 - y * y) / S ** 2), math.exp(1 / (4 * S * S)) * S * math.sqrt(math.pi) / 2 * math.erfc(y / S)


def P(g, t, S, tab, lt, weight):
    Tp = lt; E = .112 * Tp + .278 * math.log(Tp) + 2.51; D = (Tp - math.log(2 * math.pi)) / (2 * math.pi); tot = 0.
    for y in (g - t, g + t):
        if weight == 'phi':
            a, b = Phi_(y, S)
        else:
            a = max(math.exp(-y * y / S ** 2), float(np.interp(y, tab[0], tab[1]))); b = float(np.interp(y, tab[0], tab[2]))
        tot += (2 * E + 1) * a + D * b
    return tot


def U(S, t, a):
    d = np.linspace(a, .5, 2001); return float((2 * np.exp((d * d - t * t) / (S * S)) * np.cos(2 * t * d / (S * S))).max())


def g_of(dens, S, t, a, tab, lt, weight):
    ex = dens - U(S, t, a); lo = t + (S / math.sqrt(2) if weight == 'hat' else 1e-9); hi = 8.
    if P(hi, t, S, tab, lt, weight) >= ex: return math.inf, False
    if P(lo, t, S, tab, lt, weight) < ex: return lo, True
    for _ in range(45):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if P(m, t, S, tab, lt, weight) < ex else (m, hi)
    return hi, False


def table():
    L, A, psi = load(); t0 = time.time(); Q = np.zeros((len(SG), len(TG)))
    C = np.abs(np.cos(np.outer(TG, L[:1])))  # shape check
    for i, S in enumerate(SG):
        w = A * np.exp(-(S * L) ** 2 / 4)
        for j, t in enumerate(TG):
            Q[i, j] = float(w @ np.abs(np.cos(t * L)))
        print(S, round(time.time() - t0), flush=True)
    B = np.array([float(A @ np.exp(-(S * L) ** 2 / 4)) for S in SG])
    np.savez(HERE / 'table_Bt.npz', Q=Q, B=B, psi=psi)


def case(name, a, weight):
    L, A, psi = load(); lt = logT(name); T0 = time.time(); d = np.load(HERE / 'table_Bt.npz'); Q = d['Q']; res = dict(T=name, a=a, weight=weight)
    # S_0(T): root of the bracket with B-bar
    Bb = lambda S: float(A @ np.exp(-(S * L) ** 2 / 4)) + tail(S, psi)
    lo, hi = .1, 1.5
    for _ in range(45):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if A_k(lt, 0, m) - 2 * Bb(m) > 0 else (m, hi)
    S0 = hi; S1 = math.ceil(S0 * 2 ** 20) / 2 ** 20; res['S0'] = S0; res['S1'] = S1; B1 = Bb(S1)
    tab1 = env(S1)
    # (i) S = S_0, t free on [Index of a, Thumb of a] and a little beyond
    best = (math.inf, None, False); tp = math.pi * S1 * S1 / (2 * a) if a > 0 else 2.
    for t in np.linspace(.2 * tp, 1.3 * tp, 400):
        dens = S1 / (2 * math.sqrt(math.pi)) * (A_k(lt, t, S1) - 2 * B1)
        g, b = g_of(dens, S1, float(t), a, tab1, lt, weight)
        if g < best[0]: best = (g, float(t), b)
    res['centre_alone'] = dict(g=best[0], t=best[1], at_edge=best[2], t_thumb=tp if a > 0 else None, g_thumb=g_of(S1 / (2 * math.sqrt(math.pi)) * (A_k(lt, tp, S1) - 2 * B1), S1, tp, a, tab1, lt, weight)[0] if a > 0 else None)
    # (ii) grid, then descent
    grid = []
    tabs = {}
    for i, S in enumerate(SG):
        S = float(S); tab = env(S) if weight == 'hat' else None; tl = tail(S, psi)
        for j, t in enumerate(TG):
            t = float(t); dens = S / (2 * math.sqrt(math.pi)) * (A_k(lt, t, S) - 2 * (Q[i, j] + tl))
            if dens <= 0: continue
            g, b = g_of(dens, S, t, a, tab, lt, weight)
            if g < math.inf: grid.append((g, S, t))
    grid.sort(); res['grid_best'] = grid[:6]
    if not grid:
        res['free'] = None
    else:
        tab_c = {}
        def G(S, t):
            if S <= .1 or t <= 0: return math.inf
            q = float((A * np.exp(-(S * L) ** 2 / 4)) @ np.abs(np.cos(t * L))); dens = S / (2 * math.sqrt(math.pi)) * (A_k(lt, t, S) - 2 * (q + tail(S, psi)))
            if dens <= 0: return math.inf
            if weight == 'hat' and S not in tab_c: tab_c.clear(); tab_c[S] = env(S)
            return g_of(dens, S, t, a, tab_c.get(S), lt, weight)[0]
        finals = []; starts = []
        for g0, S, t in grid:
            if all(abs(S - x[1]) + abs(t - x[2]) > .05 for x in starts): starts.append((g0, S, t))
            if len(starts) == 3: break
        for g0, S, t in starts:
            g = G(S, t); h = 2.0 ** -7
            while h >= 2.0 ** -18:
                moved = False
                for u, v in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)):
                    x = G(S + u * h, t + v * h)
                    if x < g: g, S, t = x, S + u * h, t + v * h; moved = True; break
                if not moved: h /= 2
            finals.append(dict(g=g, S=S, t=t, start=(g0,)))
        finals.sort(key=lambda r: r['g']); res['free'] = finals[0]; res['others'] = finals[1:]
    res['seconds'] = round(time.time() - T0)
    json.dump(res, open(HERE / f"case_{name}_{a}_{weight}.json", 'w', encoding='utf-8'), indent=1)
    print(name, a, weight, {k: res[k] for k in ('S1', 'centre_alone', 'free', 'seconds')}, flush=True)


if __name__ == '__main__':
    if sys.argv[1] == 'table': table()
    else: case(sys.argv[2], float(sys.argv[3]), sys.argv[4])
