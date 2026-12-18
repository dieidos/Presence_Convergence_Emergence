"""Pilot, in doubles. K(S) on [H, H + 10] and O, r, S_m, delta*. Decides nothing.
  pilot_major.py phases           -> phases X = 10^8 at H, in balls, into cache/ (next to this script, created on demand)
  pilot_major.py K S1,S2,...      -> K_pilot_S.json (one file per S)
  pilot_major.py O                -> major_pilot.json (reads the K_pilot_*.json)
Pilot numbers: grid 1/64 in tau, 6 refined minima; 1/2048 in y; 2001 deviations. Declared; none of them enters a certificate."""
import json, math, sys, time, os, glob
from pathlib import Path
import numpy as np
HERE = Path(os.path.dirname(os.path.abspath(__file__))); X = 10 ** 8; H = 3000175332800; KAPPA = 6; LW = 10.
SCR = HERE / 'cache'
AP = 0.5772156649015329 + math.pi / 2 + 3 * math.log(2); TH = math.log(4) * (1 + math.log2(X) / math.sqrt(X)); LX = math.log(X)
DELTAS = [.28, .3, .35, .4, .45, .49]


def phases():
    from flint import arb, ctx
    sys.path.insert(0, str(HERE.parent.parent.parent / '5_The_P_cycle' / '51_Barrier_for_upper_bounds' / '06_Proposition_5_1_a'))
    from zone_aligned import lambda_terms
    SCR.mkdir(exist_ok=True)
    ctx.prec = 128; n, p = lambda_terms(X); N = len(n); L = np.empty(N); Lam = np.empty(N); ph = np.empty(N); two = 2 * arb.pi(); Ta = arb(H); t0 = time.time()
    for j in range(N):
        a = int(n[j]); l = arb(a).log(); x = Ta * l; x = x - (x / two).floor() * two
        L[j] = float(l.mid()); ph[j] = float(x.mid()); Lam[j] = L[j] if int(p[j]) == a else math.log(int(p[j]))
    np.savez(SCR / 'ph_H.npz', n=n, L=L, Lam=Lam, ph=ph); print('phases', round(time.time() - t0))


def tail(S, psi):
    f = X ** -.5 * math.exp(-(S * LX) ** 2 / 4); I = math.exp(1 / (4 * S * S)) * math.sqrt(math.pi) / S * math.erfc(S / 2 * (LX - 1 / S ** 2))
    return -psi * f + TH * (X * f + I)


def Aplus(S):
    """A+ of upper_cert.py (bound on the upper side, formula of the article), a_psi in closed form."""
    k = KAPPA; cp = H + LW + k * S; cm = H - k * S
    eps = math.erfc(k) * (AP + 3 + 2 * math.log(2 + H + LW + k * S)) + S * math.exp(-k * k) / math.sqrt(math.pi)
    return math.log(cp / (2 * math.pi)) + 2 / cm + eps + math.erfc(k) * math.log(math.pi)


def K_pil(Ss):
    d = np.load(SCR / 'ph_H.npz'); L, Lam, ph = d['L'], d['Lam'], d['ph']; rs = Lam / np.sqrt(d['n'].astype(float)); psi = float(Lam.sum()) * (1 - 1e-12)
    for S in Ss:
        t0 = time.time(); w = rs * np.exp(-(S * L) ** 2 / 4); wl = w * L; wll = wl * L
        gr = np.arange(0, LW + 1 / 128, 1 / 64); v = np.array([w @ np.cos(ph + x * L) for x in gr])
        idx = [i for i in range(len(gr)) if (i == 0 or v[i] <= v[i - 1]) and (i == len(gr) - 1 or v[i] <= v[i + 1])]
        idx = sorted(idx, key=lambda i: v[i])[:6]; best = (1e9, None)
        for i in idx:
            x = float(gr[i])
            for _ in range(5):
                c = ph + x * L; f1 = -(wl @ np.sin(c)); f2 = -(wll @ np.cos(c))
                if f2 > 0: x = min(LW, max(0., x - f1 / f2))
            val = float(w @ np.cos(ph + x * L))
            if val < best[0]: best = (val, x)
        T0 = tail(S, psi)
        K = S / (2 * math.sqrt(math.pi)) * (Aplus(S) - 2 * (best[0] - T0))
        json.dump(dict(S=S, K=K, Pmin=best[0], tmin=best[1], T0=T0, Aplus=Aplus(S), s=round(time.time() - t0)), open(HERE / f'K_pilot_{S}.json', 'w'), indent=1)
        print(S, K, best, T0, round(time.time() - t0), flush=True)


def env_neg(S, m=.5):
    dy = 1 / 2048; Ym = 6.; Y = np.arange(0, Ym + dy / 2, dy); d = np.linspace(0, m, 2001)[:, None]
    f = np.zeros_like(Y); B = 4000
    for i in range(0, len(Y), B):
        yy = Y[i:i + B]; v = np.exp((d * d - yy * yy) / S ** 2) * (-np.cos(2 * yy * d / S ** 2)); f[i:i + B] = np.maximum(0, v).max(axis=0)
    h = np.maximum.accumulate(f[::-1])[::-1]
    return Y, h, np.concatenate([np.cumsum(((h[1:] + h[:-1]) / 2 * dy)[::-1])[::-1], [0.]])


def ED(Y_=6):
    T = H + 10 + Y_; lt = math.log(T); return .112 * lt + .278 * math.log(lt) + 2.51, (lt - math.log(2 * math.pi)) / (2 * math.pi)


def O_of(r, tab):
    E, D = ED(); return 2 * ((2 * E + 1) * float(np.interp(r, tab[0], tab[1])) + D * float(np.interp(r, tab[0], tab[2])))


def r_of(delta, S, K, tab):
    W = 2 * math.exp(delta ** 2 / S ** 2)
    if W - K - O_of(5.9, tab) <= 0: return None
    lo, hi = 0., 5.9
    if W - K - O_of(0., tab) > 0: return 0.
    for _ in range(50):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if W - K - O_of(m, tab) > 0 else (m, hi)
    return hi


def delta_gap(delta, S, K, tab):
    """(Gap): at distance < L = 5, deviation <= delta - Delta; beyond, 1/2. Smallest Delta at the pilot."""
    W = 2 * math.exp(delta ** 2 / S ** 2); E, D = ED(); best = None
    for G in np.arange(.0, min(.4, delta), .002):
        tn = env_neg(S, delta - G) if False else None
    return None


def O_run():
    rows = sorted((json.load(open(f)) for f in glob.glob(str(HERE / 'K_pilot_*.json'))), key=lambda r: r['S'])
    out = []
    E, D = ED()
    for r in rows:
        S = r['S']; K = r['K']; tab = env_neg(S); line = dict(S=S, K=K, r={}); O5 = O_of(5., tab); line['delta_threshold'] = S * math.sqrt(math.log((K + O5) / 2)); line['O5'] = O5
        # inferred L: smallest L where O < u
        lo, hi = .5, 5.9
        for _ in range(40):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if O_of(m, tab) >= 2. ** -53 else (lo, m)
        line['L_u'] = hi
        for d in DELTAS: line['r'][str(d)] = r_of(d, S, K, tab)
        out.append(line); print(S, K, line['delta_threshold'], line['L_u'], line['r'], flush=True)
    # Gap: Delta by bisection, at the S closest to the best ones only (env_neg costs ~0.5 s)
    idx = sorted(range(len(out)), key=lambda i: out[i]['delta_threshold'])[:5]; gaps = {}
    for i in idx:
        S, K = out[i]['S'], out[i]['K']; tab = env_neg(S); far = O_of(5., tab); gaps[str(S)] = {}
        for d in DELTAS:
            W = 2 * math.exp(d * d / S ** 2)
            def ok(G):
                t2 = env_neg(S, d - G); return W - K - (2 * ((2 * E + 1) * float(t2[1][0]) + D * (float(t2[2][0]) - float(np.interp(5., t2[0], t2[2])))) + far) > 0
            lo, hi = 0., d - .01
            if ok(0.): gaps[str(S)][str(d)] = 0.; continue
            if not ok(hi): gaps[str(S)][str(d)] = None; continue
            for _ in range(9):
                m = (lo + hi) / 2
                lo, hi = (m, hi) if not ok(m) else (lo, m)
            gaps[str(S)][str(d)] = hi
        print('gap', S, gaps[str(S)], flush=True)
    res = dict(rows=out, S_m={}, gaps=gaps)
    for d in DELTAS:
        c = [(x['r'][str(d)], x['S']) for x in out if x['r'][str(d)] is not None]; res['S_m'][str(d)] = min(c) if c else None
    res['threshold'] = min((x['delta_threshold'], x['S']) for x in out); json.dump(res, open(HERE / 'major_pilot.json', 'w'), indent=1)
    print(res['S_m'], res['threshold'])


if __name__ == '__main__':
    if sys.argv[1] == 'phases': phases()
    elif sys.argv[1] == 'K': K_pil([float(x) for x in sys.argv[2].split(',')])
    else: O_run()
