"""Aligned version of the zone map (w.py): Erdos theta_X, X = 10^8, fine bracket, no grid, kappa = 6 (V1 at H).
Bracket: A_kappa(S, c) - 2 Bbar(S) - (4 sqrt(pi)/S) e^{(1/4 - c^2)/S^2},
  A_kappa = log(x/2pi) - 1/x - (log(x/2) - 1/x + a_psi + 1) erfc(kappa), x = c - kappa S.
Bbar = sum_{n<=X} Lambda(n) n^{-1/2} e^{-S^2 log^2 n/4} - psi_low(X) f(X) + theta_X (X f(X) + int_{log X}^inf e^{u/2 - S^2 u^2/4} du),
  a_psi = gamma + pi/2 + 3 log 2.
Usage: python -X utf8 zone_aligned.py cert 4    -> zone_cert.json (balls, S_0 at the five displayed heights;
       4 = number of worker processes)"""
import sys, os, json, math, time
import numpy as np
from pathlib import Path
HERE = Path(os.path.abspath(__file__)).parent
X = 10 ** 8; KAPPA = 6
DISPLAYED = {3: '1.05', 6: '0.721', 20: '0.465', 100: '0.326', 300: '0.279'}   # values displayed in the paper


def lambda_terms(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, math.isqrt(N) + 1):
        if s[i]: s[i * i::i] = False
    P = np.flatnonzero(s).astype(np.int64)
    ns = [P]; ps = [P]; pw, pb = [], []
    for p in P[P <= math.isqrt(N)].tolist():
        v = p * p
        while v <= N: pw.append(v); pb.append(p); v *= p
    ns.append(np.array(pw, np.int64)); ps.append(np.array(pb, np.int64))
    return np.concatenate(ns), np.concatenate(ps)


# ---------- double precision
class Dbl:
    def __init__(self):
        n, p = lambda_terms(X); self.L = np.log(n.astype(float)); lam = np.log(p.astype(float)); self.A = lam / np.sqrt(n.astype(float)); self.psi = float(lam.sum())
        self.th = math.log(4) * (1 + math.log2(X) / math.sqrt(X)); self.lX = math.log(X); self.ap = 0.5772156649015329 + math.pi / 2 + 3 * math.log(2)

    def B(self, S):
        f = X ** -.5 * math.exp(-(S * self.lX) ** 2 / 4)
        I = math.exp(1 / (4 * S * S)) * math.sqrt(math.pi) / S * math.erfc(S / 2 * (self.lX - 1 / S ** 2))
        return float(np.sum(self.A * np.exp(-(S * self.L) ** 2 / 4))) - self.psi * f + self.th * (X * f + I)

    def A_k(self, S, logc):
        """log c as input: x = c - kappa S, exact for moderate c, c itself for huge c."""
        c = math.exp(logc) if logc < 700 else None
        if c is not None and logc < 60:
            x = c - KAPPA * S; lx = math.log(x); inv = 1 / x
        else:
            lx = logc; inv = 0.
        return lx - math.log(2 * math.pi) - inv - (lx - math.log(2) - inv + self.ap + 1) * math.erfc(KAPPA)

    def poles(self, S, logc):
        if logc > 5.5 * math.log(10): return 0.
        c = math.exp(logc); return 4 * math.sqrt(math.pi) / S * math.exp(max((.25 - c * c) / S ** 2, -700.))

    def Phi(self, S, logc): return self.A_k(S, logc) - 2 * self.B(S) - self.poles(S, logc)

    def S0(self, logc):
        lo, hi = .05, 10.
        assert self.Phi(hi, logc) > 0
        for _ in range(55):
            m = (lo + hi) / 2
            if self.Phi(m, logc) > 0: hi = m
            else: lo = m
        return hi


# ---------- balls (Arb)
def head_worker(args):
    from flint import arb, ctx
    ctx.prec = 128
    s, part, nparts, want_psi = args
    n, p = lambda_terms(X); n = n[part::nparts]; p = p[part::nparts]
    # the exact dyadic abscissa (a float), as in Bbar and Abar
    S = arb(s); q = S * S / 4; tot = arb(0); psi = arb(0)
    for a, b in zip(n.tolist(), p.tolist()):
        l = arb(a).log(); lam = l if a == b else arb(b).log()
        tot += lam * arb(a).rsqrt() * (-(q * l * l)).exp()
        if want_psi: psi += lam
    return tot.str(60, radius=True), psi.str(60, radius=True)


def cert(nproc):
    import multiprocessing as mp
    from flint import arb, ctx
    t0 = time.time(); D = Dbl(); ctx.prec = 128
    Sdbl = {lc: D.S0(lc * math.log(10)) for lc in DISPLAYED}
    del D
    jobs = []
    for lc, s in Sdbl.items():
        hi = math.ceil(s * 2 ** 30) / 2 ** 30; jobs += [(lc, hi), (lc, hi - 2.0 ** -30)]
    Ss = sorted({s for _, s in jobs} | {6.0})
    with mp.get_context('spawn').Pool(nproc) as pool:
        out = {}
        for s in Ss:
            res = pool.map(head_worker, [(s, i, nproc, s == Ss[0]) for i in range(nproc)])
            out[s] = sum((arb(r[0]) for r in res), arb(0))
            if s == Ss[0]: psi = sum((arb(r[1]) for r in res), arb(0))
            print('head', s, out[s].str(12), round(time.time() - t0), flush=True)
    PI = arb.pi(); LX = arb(X).log(); th = arb(4).log() * (1 + LX / arb(2).log() / arb(X).sqrt()); ap = arb.const_euler() + PI / 2 + 3 * arb(2).log()
    ef = arb(KAPPA).erfc()

    def Bbar(s):
        S = arb(s); al = S * S / 4; f = arb(X).rsqrt() * (-(al * LX * LX)).exp()
        I = (1 / (4 * S * S)).exp() * PI.sqrt() / S * (S / 2 * (LX - 1 / (S * S))).erfc()
        return out[s] - psi.lower() * f + th * (X * f + I)

    def Abar(s, c):
        x = c - KAPPA * arb(s); return (x / (2 * PI)).log() - 1 / x - ((x / 2).log() - 1 / x + ap + 1) * ef

    def Phi(s, c):
        S = arb(s); return Abar(s, c) - 2 * Bbar(s) - 4 * PI.sqrt() / S * ((arb('0.25') - c * c) / (S * S)).exp()
    rows = []
    for lc, s in Sdbl.items():
        c = arb(10) ** lc; hi = math.ceil(s * 2 ** 30) / 2 ** 30; lo = hi - 2.0 ** -30
        vh, vl = Phi(hi, c), Phi(lo, c)
        R = 1 / (c / (2 * PI)).log(); bh = Bbar(hi)
        rows.append(dict(log10c=lc, displayed=DISPLAYED[lc], S_upper=hi, S_lower=lo, bracket_upper=vh.str(10), bracket_lower=vl.str(10), upper_positive=bool(vh > 0), lower_negative=bool(vl < 0),
                         delta_n_upper=(arb(hi) ** 2 / (8 * R)).str(10), eight_R_B_upper=(8 * R * bh).str(14)))
        print(rows[-1], flush=True)
    # Coverage for c >= 10^3: slope on [0.03, 6], then [6, 10]
    c3 = arb(10) ** 3; max_slope = KAPPA / (c3 - 6 * KAPPA) * (1 + 1 / (c3 - 6 * KAPPA))
    g = lambda s: arb(s) * arb(2).log() ** 3 / arb(2).sqrt() * (-(arb(s) * arb(2).log()) ** 2 / 4).exp()
    cover = dict(max_slope=max_slope.str(8), gain_003=g(.03).str(8), gain_6=g(6.).str(8), slope_ok=bool(g(.03) > max_slope and g(6.) > max_slope),
                 A10_minus_2B6=(Abar(10., c3) - 2 * Bbar(6.0)).str(8), coverage_6_10=bool(Abar(10., c3) - 2 * Bbar(6.0) > 0))
    print(cover, flush=True)
    json.dump(dict(X=X, kappa=KAPPA, theta=th.str(30), a_psi=ap.str(30), psi=psi.str(30), rows=rows, coverage=cover, seconds=round(time.time() - t0)),
              open(HERE / 'zone_cert.json', 'w', encoding='utf-8'), indent=1, ensure_ascii=False)


if __name__ == '__main__':
    if sys.argv[1] == 'cert': cert(int(sys.argv[2]))
    else: sys.exit(__doc__)
