"""g_w in balls by the stated laws (C5, C10, C11, V2: see the comments). Mean of the two centres, x1 in [H, H + L].
Usage:
  cert_laws.py laws NAME X S t a nproc [k J]       k and J inferred when absent
  cert_laws.py old NAME X S t a nproc              the old posed values, control 1 (needs cert_w.py, not part of this deposit)
  cert_laws.py plan X S t                          law of J and of k, costs measured
Writes cert_laws_NAME.json. S, t, g are exact doubles."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import heapq, json, math, multiprocessing as mp, sys, time
from pathlib import Path
import numpy as np
from flint import arb, acb, ctx
HERE = Path(__file__).parent
H = 3000175332800; LW = 10.
U_ = arb(2) ** -53        # C11


def _rnd(x):
    return x.str(70, radius=True)


def worker(args):
    from window_shared import lambda_terms
    ctx.prec = 192          # C10
    X, S_f, t_f, anchors, J, with_moment = args
    S = arb(S_f); t = arb(t_f); q = S * S / 4; Ha = arb(H)
    n, p = lambda_terms(X)
    acc = [[arb(0) for _ in range(J + 1)] for _ in anchors]
    tau = [arb(x) for x in anchors]; M = arb(0); psi = arb(0); rng = range(J + 1)
    for a, b in zip(n.tolist(), p.tolist()):
        ln = arb(a).log(); lam = ln if a == b else arb(b).log()
        g = lam * arb(a).rsqrt() * (-(q * ln * ln)).exp()
        term = g * (t * ln).cos(); pw = []
        for j in rng:
            pw.append(term); term = term * ln
        if with_moment:
            mm = g
            for j in rng:
                mm = mm * ln
            M += mm * ln if False else mm; psi += lam
        ph0 = Ha * ln
        for i, tt in enumerate(tau):
            s_, c_ = (ph0 + tt * ln).sin_cos()
            ac = acc[i]
            for j in rng:
                m = j & 3
                if m == 0:
                    ac[j] += pw[j] * c_
                elif m == 1:
                    ac[j] -= pw[j] * s_
                elif m == 2:
                    ac[j] -= pw[j] * c_
                else:
                    ac[j] += pw[j] * s_
    return [[_rnd(v) for v in ac] for ac in acc], _rnd(M) if with_moment else None, _rnd(psi) if with_moment else None


class Piece:
    def __init__(self, coef):
        f = arb(1); self.c = []
        for j, x in enumerate(coef):
            if j:
                f = f * j
            self.c.append(x / f)

    def at(self, s):
        v = arb(0)
        for x in reversed(self.c):
            v = v * s + x
        return v

    def box(self, lo, hi):
        s = arb((lo + hi) / 2, (hi - lo) / 2); m = arb((lo + hi) / 2); d = arb(0); w = arb(0)
        for x in reversed(self.c):
            d = d * s + w; w = w * s + x
        return (self.at(m) + d * arb(0, (hi - lo) / 2)).upper()


def heap_top(u, heap, low):
    """Certified upper bound of the sup over the active cells: the exact maximum of the bound u just popped, of every
    bound still in the heap (last field of each entry) and of low. The heap is ordered by doubles, so the popped bound
    may lie below another one by less than a unit in the last place; cells pruned at bound <= low lie below low."""
    top = u if u > low else low
    for e in heap:
        if e[-1] > top:
            top = e[-1]
    return top


def float_up(x):
    """A double >= every point of the ball x (its upper end, rounded towards +infinity). Read contract: the JSON number
    is >= the upper end both as the binary64 a JSON parser returns and as its shortest decimal text read exactly."""
    from decimal import Decimal; from fractions import Fraction
    v = x.upper(); m, e = v.man_exp(); vq = Fraction(int(m)) * Fraction(2) ** int(e); f = float(v)
    while Fraction(f) < vq or Fraction(Decimal(repr(f))) < vq:
        f = math.nextafter(f, math.inf)
    assert arb(f) >= v
    return f


def sup_pieces(pieces, r, tol_arb):
    """One heap over all pieces. Bound of the sup, in balls, stopped at upper - lower < tol. Returns (upper, lower, piece, evals).
    The upper bound returned is the maximum over all active cells (heap_top), so that it dominates every cell and the lower bound."""
    low = arb(-1000); heap = []; cnt = 0; evals = 0
    for ip, p in enumerate(pieces):
        for sign in (0, 1):
            lo, hi = (-r, 0.) if sign == 0 else (0., r)
            u = p.box(lo, hi); evals += 1
            heapq.heappush(heap, (-float(u), cnt, ip, lo, hi, u)); cnt += 1
    while True:
        _, _, ip, lo, hi, u = heapq.heappop(heap)
        m = (lo + hi) / 2; val = pieces[ip].at(arb(m)).lower(); evals += 1
        if val > low:
            low = val; lp = ip
        if u - low < tol_arb or hi - lo < 2.0 ** -60:
            top = heap_top(u, heap, low)
            if top - low < tol_arb or hi - lo < 2.0 ** -60:
                return top, low, ip, evals, hi - lo
        for a_, b_ in ((lo, m), (m, hi)):
            v = pieces[ip].box(a_, b_); evals += 1
            if v > low:
                heapq.heappush(heap, (-float(v), cnt, ip, a_, b_, v)); cnt += 1


def U_mv(S, t, a, b, tol_arb):
    """Sup of 2 e^{(d^2-t^2)/S^2} cos(2 t d/S^2) on [a, b], mean-value form, one heap."""
    S2 = S * S

    def f(d):
        return 2 * ((d * d - t * t) / S2).exp() * (2 * t * d / S2).cos()

    def box(x, y):
        m = arb((x + y) / 2); d = arb((x + y) / 2, (y - x) / 2); v = 2 * t * d / S2; e = 2 * ((d * d - t * t) / S2).exp()
        fp = e * (2 * d / S2 * v.cos() - 2 * t / S2 * v.sin())
        return (f(m) + fp * arb(0, (y - x) / 2)).upper()
    low = f(arb(a)).lower(); vb = f(arb(b)).lower(); low = vb if vb > low else low   # the edge b as well: at t ~ 0, the sup lies there
    u0 = box(a, b); heap = [(-float(u0), 0, a, b, u0)]; c = 1
    while True:
        if not heap:      # every box below the lower bound: the sup is at the edge a (an empty heap used to raise IndexError here)
            return low, low
        _, _, x, y, u = heapq.heappop(heap)
        m = (x + y) / 2; v = f(arb(m)).lower()
        if v > low:
            low = v
        if u - low < tol_arb or y - x < 2.0 ** -60:
            top = heap_top(u, heap, low)
            if top - low < tol_arb or y - x < 2.0 ** -60:
                return top, low
        for p, q in ((x, m), (m, y)):
            w = box(p, q)
            if w > low:
                heapq.heappush(heap, (-float(w), c, p, q, w)); c += 1


def eps_of(apsi, k, S, cmax, PI):
    return arb(k).erfc() * (apsi + 3 + 2 * (2 + cmax + k * S).log()) + S * (-(arb(k) * k)).exp() / PI.sqrt()


def a_psi_law(S, cmax, PI):
    """V2: doubling of the subdivision of [0, 1] until its gain on eps_kappa is below u."""
    n = 1; prev = None; A0 = (arb(H) / (2 * PI)).log()
    while True:
        a = arb(0)
        for i in range(n):
            y = arb((2 * i + 1) / (2 * n), 1 / (2 * n)); v = abs(acb(arb('0.25'), y).digamma().real)
            if v.upper() > a.upper():
                a = v.upper()
        k = 1
        while not eps_of(a, k, S, cmax, PI) < 2 * U_ * A0:
            k += 1
        if prev is not None and (prev - a) * arb(k).erfc() < U_:
            return a, k, n
        prev = a; n *= 2


def parts(S_f, t_f, a, Qup, psi, X, tol, old=False):
    ctx.prec = 256
    S = arb(S_f); t = arb(t_f); PI = arb.pi(); HA = arb(H); LX = arb(X).log(); x = arb(X)
    th = arb(4).log() * (1 + LX / arb(2).log() / x.sqrt())       # C5
    al = S * S / 4; u0 = 1 / (S * S); f = x.rsqrt() * (-(al * LX * LX)).exp()
    I0 = (PI / al).sqrt() / 2 * (al.sqrt() * (LX - u0)).erfc() * (1 / (4 * S * S)).exp()
    tail = -psi * f + th * (x * f + I0)
    cmax = HA + LW + t
    if old:
        apsi = arb(0); n_a = 2000
        for i in range(2000):
            y = arb((2 * i + 1) / 4000, 1 / 4000); v = abs(acb(arb('0.25'), y).digamma().real)
            if v.upper() > apsi.upper():
                apsi = arb(v.upper())
        k = 1
        while not eps_of(apsi, k, S, cmax, PI) < arb(2) ** -52 * (HA / (2 * PI)).log():
            k += 1
    else:
        apsi, k, n_a = a_psi_law(S, cmax, PI)
    c0 = HA - t; cm = c0 - k * S
    poles = 4 * PI.sqrt() / S * ((arb('0.25') - c0 ** 2) / (S * S)).exp()
    A = (cm / (2 * PI)).log() - 2 / cm - eps_of(apsi, k, S, cmax, PI) - poles
    Qbar = Qup + tail
    dens = S / (2 * PI.sqrt()) * (A - 2 * Qbar)
    return dict(S=S, t=t, kappa=k, A=A, tail=tail, Qbar=Qbar, dens=dens, cmax=cmax, apsi=apsi, n_a=n_a)


def side(P):
    S, t, cmax = P['S'], P['t'], P['cmax']; PI = arb.pi()
    A_, B_, E_ = arb('0.112'), arb('0.278'), arb('2.51')

    def Rof(Y):
        tot = arb(0); j = 0; lc = (2 * cmax).log()
        while True:
            term = 4 * (lc + arb(1 + j).log() + 8) * ((arb('0.25') - (arb(Y) + j) ** 2) / (S * S)).exp(); tot += term
            if j > 2 and term < arb(2) ** -200 * tot:
                return tot
            j += 1
    Y = 1
    while not Rof(Y) < 2 * U_:
        Y += 1
    R = Rof(Y); TT = cmax + Y; Lg = TT.log(); Eb = A_ * Lg + B_ * Lg.log() + E_; D = (Lg - (2 * PI).log()) / (2 * PI) + 1 / TT

    def mg(g, U):
        g = arb(g); tot = arb(0)
        for y in (g - t, g + t):
            tot += (2 * Eb + 1) * ((arb('0.25') - y * y) / (S * S)).exp() + D * (1 / (4 * S * S)).exp() * S * PI.sqrt() / 2 * (y / S).erfc()
        return P['dens'] - U - tot - R
    return mg, Y, R


def run(mode, name, X, S_f, t_f, a, nproc, k=None, J=None):
    t0 = time.time()
    if mode == 'old':
        r = .125; anchors = [r * (2 * i + 1) for i in range(40)]; J = 12; tol = arb('1e-7')
    else:
        r = LW / 2 ** (k + 1); anchors = [r * (2 * i + 1) for i in range(2 ** k)]; tol = U_
    parts_a = [anchors[i::nproc] for i in range(nproc)]
    if nproc > 1:
        with mp.get_context('spawn').Pool(nproc) as pool:
            res = pool.map(worker, [(X, S_f, t_f, parts_a[i], J, i == 0) for i in range(nproc)])
    else:
        res = [worker((X, S_f, t_f, parts_a[0], J, True))]
    print(name, 'sums', round(time.time() - t0), flush=True)
    ctx.prec = 192
    M = arb(res[0][1]); psi = arb(res[0][2]); fact = arb(1)
    for j in range(1, J + 2):
        fact *= j
    rem = M * arb(r) ** (J + 1) / fact
    pieces = []; where = []
    for i in range(nproc):
        for x, co in zip(parts_a[i], res[i][0]):
            pieces.append(Piece([arb(s) for s in co])); where.append(x)
    up, low, ip, evals, wid = sup_pieces(pieces, r, tol)
    print(name, 'sup', up.str(25), 'low', low.str(25), 'remainder', rem.str(6), 'anchor', where[ip], 'evals', evals, 'width', wid, round(time.time() - t0), flush=True)
    ctx.prec = 256
    Qup = (arb(up) + rem + (arb(2) ** -40 if mode == 'old' else arb(0)))
    P = parts(S_f, t_f, a, Qup, psi, X, tol, old=mode == 'old')
    if mode == 'old':
        # U as in cert_w.py
        import cert_w
        Uu = cert_w.U_ball(P['S'], P['t'], a); Ul = Uu
    else:
        Uu, Ul = U_mv(P['S'], P['t'], a, .5, U_)
    mg, Y, R = side(P)
    lo, hi = t_f + 1e-9, 14.
    for _ in range(70):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if mg(m, Uu) > 0 else (m, hi)
    g = None
    for j in ((40,) if mode == 'old' else range(52, 0, -4)):
        c = math.ceil(hi * 2 ** j) / 2 ** j; mc = mg(c, Uu)
        if mc > 0:
            g = c; below = mg(c - 2.0 ** -j, Uu); break
    out = dict(name=name, mode=mode, X=X, S=S_f, t=t_f, a=a, k=k, r=r, J=J, taylor_remainder=str(rem), remainder_below_u=bool(rem < U_), sup_head=str(up), sup_head_low=str(low), sup_gap=str(up - low), anchor=where[ip], evals_sup=evals, final_width=wid, kappa=P['kappa'], Y=Y, a_psi=str(P['apsi']), n_a_psi=P['n_a'], tail=str(P['tail']), Qbar=str(P['Qbar']), A=str(P['A']), density=str(P['dens']), U=str(Uu), R=str(R), g=g, j=j, margin=str(mc), margin_notch_below=str(below), notch_below_negative=bool(below < 0), duration=round(time.time() - t0))
    (HERE / f'cert_laws_{name}.json').write_text(json.dumps(out, indent=1), encoding='utf-8')
    print(out, flush=True)


def plan(X, S_f, t_f):
    from window_shared import phases
    n, L, Lam, ph, rad = phases(X); w = Lam / np.sqrt(n.astype(float)) * np.exp(-(S_f * L) ** 2 / 4)
    logM = {}
    for j in range(1, 500):
        logM[j] = math.log(float((w * (L / L.max()) ** j).sum())) + j * math.log(float(L.max()))
    ctx.prec = 192
    x = arb(1234567).log(); y = arb('0.001'); N = 20000; T = time.time()
    for _ in range(N):
        z = y * x
    c_mul = (time.time() - T) / N; T = time.time()
    for _ in range(N):
        z = y + x
    c_add = (time.time() - T) / N; T = time.time()
    for _ in range(N):
        z = (y + x).sin_cos()
    c_sc = (time.time() - T) / N
    rows = []
    for k in range(0, 8):
        r = LW / 2 ** (k + 1); J = 1
        while logM[J + 1] + (J + 1) * math.log(r) - math.lgamma(J + 2) >= -53 * math.log(2):
            J += 1
        cost = 2 ** k * (c_sc + (J + 1) * (c_mul + c_add + .1e-6)) + (J + 1) * (2 * c_mul + .1e-6) + 8e-6
        rows.append(dict(k=k, r=r, J=J, cost_per_term_us=cost * 1e6, core_s=cost * len(n)))
        print(rows[-1], flush=True)
    return rows


if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'plan':
        plan(int(float(sys.argv[2])), float(sys.argv[3]), float(sys.argv[4]))
    else:
        name = sys.argv[2]; X = int(float(sys.argv[3])); S_f = float(sys.argv[4]); t_f = float(sys.argv[5]); a = float(sys.argv[6]); nproc = int(sys.argv[7])
        k = int(sys.argv[8]) if len(sys.argv) > 8 else None; J = int(sys.argv[9]) if len(sys.argv) > 9 else None
        run(mode, name, X, S_f, t_f, a, nproc, k, J)
