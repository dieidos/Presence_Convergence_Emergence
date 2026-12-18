"""In balls. K(S), upper bound of k_S on [H, H + 10], X = 10^8; O by cells, exact sup weight; r and threshold.
  cert_major.py K S nproc          -> certificates/K_cert_S.json: K(S), Taylor (remainder < u), min up to u (cert_laws); K_upper: a double rounded up, read back exactly
  cert_major.py O S delta,... m    -> certificates/O_cert_S_m.json: r(delta) and threshold, cell 2^-m; Delta(delta) with gap=1
Reads cache/ph_H.npz, written by pilot_major.py phases (run it first).
Laws: E, D, R, Y from lib_overnight (T7); A+ of upper_cert.py, a_psi in closed form. Posed numbers are declared."""
import json, math, os, sys, time, multiprocessing as mp, heapq
from pathlib import Path
HERE = Path(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, str(HERE.parent.parent.parent / '5_The_P_cycle' / '52_Certified_window' / '07_Theorem_5_2_c' / 'window'))
from flint import arb, ctx
import cert_laws as C
import lib_overnight as N
H = C.H; X = 10 ** 8; LW = 10.; KAPPA = 6


def plan_J(S_f):
    import numpy as np
    d = np.load(HERE / 'cache' / 'ph_H.npz'); L = d['L']; w = d['Lam'] / np.sqrt(d['n'].astype(float)) * np.exp(-(S_f * L) ** 2 / 4); Lm = float(L.max())
    logM = [None] + [math.log(float((w * (L / Lm) ** j).sum())) + j * math.log(Lm) for j in range(1, 400)]; best = None
    for k in range(0, 7):
        r = LW / 2 ** (k + 1); J = 1
        while logM[J + 1] + (J + 1) * math.log(r) - math.lgamma(J + 2) >= -53 * math.log(2): J += 1
        cost = 2 ** k * (2.5 + (J + 1) * .95) + (J + 1) * 1.
        if best is None or cost < best[0]: best = (cost, k, J)
    return best[1], best[2]


def K_cert(S_f, nproc):
    t0 = time.time(); k, J = plan_J(S_f); r = LW / 2 ** (k + 1); anchors = [r * (2 * i + 1) for i in range(2 ** k)]
    pa = [anchors[i::nproc] for i in range(nproc)]; pa = [p for p in pa if p]
    with mp.get_context('spawn').Pool(len(pa)) as pool:
        res = pool.map(C.worker, [(X, S_f, 0., pa[i], J, i == 0) for i in range(len(pa))])
    ctx.prec = 192
    M = arb(res[0][1]); psi = arb(res[0][2]); fact = arb(1)
    for j in range(1, J + 2): fact *= j
    rem = M * arb(r) ** (J + 1) / fact; pieces = []; pos = []
    for i in range(len(pa)):
        for x, co in zip(pa[i], res[i][0]):
            pieces.append(C.Piece([-arb(s) for s in co])); pos.append(x)      # -P: its sup gives the inf of P
    up, low, ip, ev, wid = C.sup_pieces(pieces, r, arb(2) ** -53)
    ctx.prec = 256; S = arb(S_f); PI = arb.pi(); tail = N.tail_of(S, psi, PI); up = arb(up); a = arb.const_euler() + PI / 2 + 3 * arb(2).log(); ka = arb(KAPPA); Ha = arb(H)
    cp = Ha + LW + ka * S; cm = Ha - ka * S
    eps = ka.erfc() * (a + 3 + 2 * (2 + Ha + LW + ka * S).log()) + S * (-(ka * ka)).exp() / PI.sqrt()
    Ap = (cp / (2 * PI)).log() + 2 / cm + eps + ka.erfc() * PI.log() + 4 * PI.sqrt() / S * ((arb('0.25') - Ha ** 2) / (S * S)).exp()
    Kb = S / (2 * PI.sqrt()) * (Ap + 2 * (up + rem + tail))
    out = dict(S=S_f, K=Kb.str(25), K_upper=C.float_up(Kb), inf_P=(-up).str(25), sup_low=low.str(20), gap=(up - arb(low)).str(5), gap_below_u=bool(up - arb(low) < arb(2) ** -53), remainder=rem.str(6), remainder_below_u=bool(rem < arb(2) ** -53),
               tail=tail.str(15), A_plus=Ap.str(25), k=k, J=J, anchor=pos[ip], seconds=round(time.time() - t0))
    json.dump(out, open(HERE / 'certificates' / f'K_cert_{S_f}.json', 'w', encoding='utf-8'), indent=1); print(out, flush=True)


class EnvNeg:
    """Decreasing envelope of y -> sup_{0<d<=m} e^{(d^2-y^2)/S^2} (-cos(2yd/S^2))^+, cells 2^-m, in balls. Order 1: left value on the cell."""

    def __init__(self, S_f, mx, mc):
        ctx.prec = 128; self.S = arb(S_f); self.S2 = self.S * self.S; self.s2 = S_f * S_f; self.mx = mx; self.dy = 2.0 ** -mc; self.PI = arb.pi()
        self.Yc = float(((arb('0.25') + self.S2 * (-(arb(2) ** -53).log())).sqrt()).upper()) + self.dy
        self.n = math.ceil(self.Yc / self.dy); self.h = [None] * (self.n + 1); self.c = [None] * (self.n + 1)
        yc = arb(self.n * self.dy); self.h[self.n] = ((arb('0.25') - yc * yc) / self.S2).exp().upper(); self.c[self.n] = (1 / (4 * self.S2)).exp() * self.S * self.PI.sqrt() / 2 * (yc / self.S).erfc()
        for i in range(self.n - 1, -1, -1):
            u = i * self.dy; v = u + self.dy; s = self.cell(u, v); a = self.h[i + 1]
            h = a if a >= s else s; self.h[i] = h; self.c[i] = self.c[i + 1] + arb(v - u) * h

    def cell(self, u, v):
        """Upper bound of the weight on [u, v] x (0, m]."""
        dmin = math.pi * self.s2 / (4 * v) * (1 - 1e-12)
        if dmin >= self.mx: return arb(0)
        yb = arb((u + v) / 2, (v - u) / 2); S2 = self.S2; best = arb(0); low = 0.; stack = [(dmin, self.mx)]; tol = self.dy
        while stack:
            a, b = stack.pop(); mid = (a + b) / 2; db = arb(mid, (b - a) / 2); dm = arb(mid); E = ((db * db - yb * yb) / S2).exp(); ph = 2 * yb * db / S2
            dp = E * (-2 * db / S2 * ph.cos() + 2 * yb / S2 * ph.sin())           # derivative in d of -f
            val = -((dm * dm - yb * yb) / S2).exp() * (2 * yb * dm / S2).cos() + dp * arb(0, (b - a) / 2)
            up = val.upper(); lo = float(val.lower())
            if up <= 0 or float(up) <= low: continue
            low = max(low, lo)
            if b - a < tol / 4 or float(up) - low <= tol * max(float(up), 0.):
                if up > best: best = up
                continue
            stack += [(a, mid), (mid, b)]
        return (best * (1 + arb(2) ** -40)).upper()      # pruning goes through doubles: margin on their rounding

    def hat(self, y):
        i = math.floor(y / self.dy)
        return self.h[min(i, self.n)] if y <= self.n * self.dy else ((arb('0.25') - arb(y) ** 2) / self.S2).exp().upper()

    def integ(self, y):
        i = math.floor(y / self.dy)
        if y >= self.n * self.dy: return (1 / (4 * self.S2)).exp() * self.S * self.PI.sqrt() / 2 * (arb(y) / self.S).erfc()
        return self.c[i + 1] + (arb((i + 1) * self.dy) - arb(y)) * self.h[i]


def zeros_counts(S):
    ctx.prec = 192; PI = arb.pi(); chigh = arb(H) + LW; Y = 1
    while not N.R_law(S, chigh, Y, PI) < 2 * N.u_(): Y += 1
    R = N.R_law(S, chigh, Y, PI); TT = chigh + Y
    return Y, R, N.E_of(TT), N.theta_D(TT, PI)


def O_cert(S_f, deltas, mc, gap):
    t0 = time.time(); K = json.load(open(HERE / 'certificates' / f'K_cert_{S_f}.json', encoding='utf-8')); Kb = arb(K['K_upper']); assert Kb.rad() == 0; ctx.prec = 192; S = arb(S_f); Y, R, E, D = zeros_counts(S); env = EnvNeg(S_f, .5, mc); ctx.prec = 192
    O = lambda r: 2 * ((2 * E + 1) * env.hat(r) + D * env.integ(r)) + R
    rows = {}
    for d in deltas:
        W = 2 * (arb(d) ** 2 / (S * S)).exp()
        lo, hi = 0., 8.
        if not W - Kb - O(hi) > 0: rows[str(d)] = None; continue
        for _ in range(40):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if not W - Kb - O(m) > 0 else (lo, m)
        rj = math.ceil(hi * 2 ** 10) / 2 ** 10; r100 = math.ceil(hi * 100 - 1e-9) / 100
        rows[str(d)] = dict(r_raw=hi, r=rj, margin=(W - Kb - O(rj)).str(8), margin_below=(W - Kb - O(rj - 2.0 ** -10)).str(8), below_negative=bool(W - Kb - O(rj - 2.0 ** -10) < 0), r_hundredth=r100, margin_hundredth=(W - Kb - O(r100)).str(6), spacings=float((arb(hi) * D).mid()))
        print(S_f, d, rows[str(d)], flush=True)
    # Threshold: smallest delta when the other zero off the line is absent within L; L_u: smallest L where O < 2u
    lo, hi = .25, 8.
    for _ in range(40):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if O(m) < 2 * N.u_() else (m, hi)
    Lu = math.ceil(hi * 2 ** 10) / 2 ** 10; O5 = O(5.); OL = O(Lu)
    threshold = S * (((Kb + O5) / 2).log()).sqrt(); thresholdL = S * (((Kb + OL) / 2).log()).sqrt()
    out = dict(S=S_f, K_upper=K['K_upper'], m=mc, Y=Y, R=R.str(6), E=E.str(12), D=D.str(12), r=rows, L_u=Lu, O_Lu=OL.str(6), O_5=O5.str(6), threshold_L5=threshold.str(12), threshold_Lu=thresholdL.str(12), seconds=round(time.time() - t0))
    if gap:
        far_h, far_i = env.hat(5.), env.integ(5.); g = {}
        for d in deltas:
            W = 2 * (arb(d) ** 2 / (S * S)).exp()
            def margin(G):
                e2 = EnvNeg(S_f, d - G, mc); ctx.prec = 192
                return W - Kb - (2 * ((2 * E + 1) * e2.hat(0.) + D * (e2.integ(0.) - e2.integ(5.)) + (2 * E + 1) * far_h + D * far_i) + R)
            G = gap_G[str(d)] if str(d) in gap_G else None
            if G is None: continue
            g[str(d)] = dict(Delta=G, margin=margin(G).str(6), below=margin(G - .001).str(6))
        out['gap'] = g
    json.dump(out, open(HERE / 'certificates' / f'O_cert_{S_f}_{mc}.json', 'w', encoding='utf-8'), indent=1); print(out, flush=True)


gap_G = {}
if __name__ == '__main__':
    if sys.argv[1] == 'K': K_cert(float(sys.argv[2]), int(sys.argv[3]))
    else:
        if len(sys.argv) > 5: gap_G.update(json.loads(sys.argv[5]))
        O_cert(float(sys.argv[2]), [float(x) for x in sys.argv[3].split(',')], int(sys.argv[4]), bool(gap_G))
