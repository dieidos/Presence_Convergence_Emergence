"""g_w and g0 with the exact-weight envelope, in balls. Keeps the Phi certificates untouched.
  cert_weights.py w NAME S t nproc k J mlist     window, X = 1e8
  cert_weights.py z NAME S t mlist               x1 >= H, slope checked
mlist: comma-separated cell exponents m (cell 2^-m), each doubling reported; the last one is the certified value."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import bisect, json, math, multiprocessing as mp, sys, time
from pathlib import Path
from flint import arb, ctx
import cert_laws as C
import recertify_window as F
HERE = Path(__file__).parent; H = C.H; LW = 10.; X = 10 ** 8


class Env:
    """Non-increasing majorant of the weight, in balls, for one S and one cell width 2^-m."""

    def __init__(self, S_f, m, t_budget=None):
        ctx.prec = 128
        self.S_f = S_f; self.S = arb(S_f); self.m = m; self.dy = 2.0 ** -m; S = self.S; self.S2 = S * S; PI = arb.pi(); self.PI = PI
        self.yL = float((3 * PI * self.S2 / 2).lower())     # below it no second lobe
        self.u_ = arb(2) ** -53
        # Yc: smallest multiple of the cell whose article tail, integral and value, is below u
        y = max(self.yL, 1.)
        while True:
            e = ((arb('0.25') - arb(y) ** 2) / self.S2).exp()
            tail = (1 / (4 * self.S2)).exp() * S * PI.sqrt() / 2 * (arb(y) / S).erfc()
            if e < self.u_ and tail < self.u_:
                break
            y += 1 / 16
        self.Yc = y; self.tail = tail; self.ecut = e
        i0 = math.floor(self.yL / self.dy); n = math.ceil(self.Yc / self.dy) - i0
        self.i0 = i0; self.n = n; self.lam = [None] * (n + 1); self.lam[n] = e.upper()   # beyond Yc: the article's bound
        self.cum = [arb(0)] * (n + 1); self.cum[n] = tail
        t0 = time.time()
        cur = self.lam[n]
        self.peak_up, self.peak_low, self.peak_y, self.peak_d = self.lobe_peak()
        for i in range(n - 1, -1, -1):
            u = (i0 + i) * self.dy; v = u + self.dy
            cur = max_arb(cur, self.lobe_sup(u, v))
            if cur >= self.peak_up:       # no lobe exceeds its certified peak
                cur = self.peak_up
            self.lam[i] = cur
            # integral on the cell: exact Gaussian when it dominates the lobes on the whole cell, else the constant upper value
            gv = (-(arb(v) ** 2) / self.S2).exp()
            if gv.lower() >= cur:
                I = S * PI.sqrt() / 2 * ((arb(u) / S).erfc() - (arb(v) / S).erfc())
            else:
                I = arb(self.dy) * max_arb(cur, (-(arb(u) ** 2) / self.S2).exp().upper())
            self.cum[i] = self.cum[i + 1] + I
        self.t_table = time.time() - t0
        self.lam_L = self.lam[0]

    def lobe_peak(self):
        """Sup of f over y >= y_L and d in the lobes k >= 1, in balls, stopped at upper - lower < u. Mean-value form in y and d."""
        import heapq
        S2 = self.S2; PI = self.PI; vmin = 3 * PI / 2

        def f(y, d):
            return ((d * d - y * y) / S2).exp() * (2 * y * d / S2).cos()

        def box(a, b, c, e):
            ym = arb((a + b) / 2); dm = arb((c + e) / 2); yb = arb((a + b) / 2, (b - a) / 2); db = arb((c + e) / 2, (e - c) / 2)
            ph = 2 * yb * db / S2
            if ph.upper() < vmin:
                return None
            E_ = ((db * db - yb * yb) / S2).exp(); cs = ph.cos(); sn = ph.sin()
            fy = E_ * (-2 * yb / S2 * cs - 2 * db / S2 * sn); fd = E_ * (2 * db / S2 * cs - 2 * yb / S2 * sn)
            return (f(ym, dm) + fy * arb(0, (b - a) / 2) + fd * arb(0, (e - c) / 2)).upper()
        low = arb(0); heap = []; c_ = 0; bestp = (None, None); ny = 64; y0 = self.yL; Yc = self.Yc
        for i in range(ny):
            a = y0 + (Yc - y0) * i / ny; b = y0 + (Yc - y0) * (i + 1) / ny
            up = box(a, b, 0., .5)
            if up is not None:
                heapq.heappush(heap, (-float(up), c_, a, b, 0., .5, up)); c_ += 1
        while heap:
            _, _, a, b, c, e, up = heapq.heappop(heap)
            for (yy, dd) in (((a + b) / 2, (c + e) / 2), ((a + b) / 2, e), ((a + b) / 2, c)):
                v = f(arb(yy), arb(dd)).lower()
                if v > low:
                    low = v; bestp = (yy, dd)
            if up - low < self.u_ or max(b - a, e - c) < 2.0 ** -40:
                top = C.heap_top(up, heap, low)      # the maximum over every active cell, not only the popped one
                if top - low < self.u_ or max(b - a, e - c) < 2.0 ** -40:
                    return top, low, bestp[0], bestp[1]
            if b - a >= e - c:
                m = (a + b) / 2; kids = ((a, m, c, e), (m, b, c, e))
            else:
                m = (c + e) / 2; kids = ((a, b, c, m), (a, b, m, e))
            for k_ in kids:
                w = box(*k_)
                if w is not None and w > low:
                    heapq.heappush(heap, (-float(w), c_, *k_, w)); c_ += 1
        return low, low, bestp[0], bestp[1]

    def lobe_sup(self, u, v):
        """Upper bound of f on y in [u, v], d in the positive lobes k >= 1."""
        S2 = self.S2; PI = self.PI; yb = arb((u + v) / 2, (v - u) / 2); best = None; k = 1
        s2 = float(S2.mid()); pi = math.pi
        while True:
            dlo = (4 * k - 1) * pi * s2 / (4 * v) * (1 - 1e-12)
            if dlo >= .5:
                break
            dhi = min(.5, (4 * k + 1) * pi * s2 / (4 * u) * (1 + 1e-12))
            stack = [(dlo, dhi)]; low = -1.
            while stack:
                a, b = stack.pop()
                mid = (a + b) / 2; dm = arb(mid); db = arb(mid, (b - a) / 2)
                E = ((db * db - yb * yb) / S2).exp(); ph = 2 * yb * db / S2
                dp = E * (2 * db / S2 * ph.cos() - 2 * yb / S2 * ph.sin())
                val = ((dm * dm - yb * yb) / S2).exp() * (2 * yb * dm / S2).cos() + dp * arb(0, (b - a) / 2)
                up = float(val.upper()); lo_ = float(val.lower())
                low = max(low, lo_)
                if up <= low:
                    continue
                if b - a < self.dy or up - low <= self.dy * max(up, 0.):      # the cell's own width sets the accuracy
                    best = up if best is None else max(best, up)
                    continue
                m = (a + b) / 2
                stack.append((a, m)); stack.append((m, b))
            k += 1
        return arb(0) if best is None else arb(best) + arb(2) ** -50

    def hat(self, y0):
        y = float(y0); g = (-(arb(y0) ** 2) / self.S2).exp().upper()
        if y >= self.Yc:
            return ((arb('0.25') - arb(y0) ** 2) / self.S2).exp().upper()
        i = max(0, min(self.n, math.floor((y - self.yL) / self.dy) if False else math.floor(y / self.dy) - self.i0))
        return max_arb(g, self.lam[i])

    def integ(self, y0):
        """Upper bound of the integral of hat on [y0, infinity)."""
        y = float(y0); S = self.S; PI = self.PI
        if y >= self.Yc:
            return (1 / (4 * self.S2)).exp() * S * PI.sqrt() / 2 * (arb(y0) / S).erfc()
        i = math.floor(y / self.dy) - self.i0
        if i >= 0:
            v = (self.i0 + i + 1) * self.dy
            return self.cum[i + 1] + (arb(v) - arb(y0)) * self.hat(y0)
        # below the first cell: max(Gaussian, lam_L) with its crossing
        yb = (self.i0) * self.dy; L = self.lam_L
        yc = S * (-(L.log())).sqrt()
        if yc.lower() >= arb(yb):      # the Gaussian dominates up to the first cell
            return self.cum[0] + S * PI.sqrt() / 2 * ((arb(y0) / S).erfc() - (arb(yb) / S).erfc())
        if arb(y0) < yc and yc.upper() < arb(yb):
            G = S * PI.sqrt() / 2 * ((arb(y0) / S).erfc() - (yc / S).erfc())
            return self.cum[0] + G + (arb(yb) - yc) * L
        return self.cum[0] + (arb(yb) - arb(y0)) * self.hat(y0)


def max_arb(a, b):
    return a if a >= b else b


def margin_fn(env, t_f, dens, U, zs):
    Eb, D, R = zs['Eb'], zs['D'], zs['R']; t = t_f

    def mg(g):
        tot = arb(0); arbg = arb(g); tb = arb(t)
        for y in (arbg - tb, arbg + tb):
            yu = y.upper()
            tot += (2 * Eb + 1) * env.hat(yu) + D * env.integ(yu)
        return dens - U - tot - R
    return mg


def solve(mg, t_f, S_f):
    lo, hi = t_f + S_f / math.sqrt(2), 6.
    if mg(hi) <= 0:
        return None
    for _ in range(70):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if mg(m) > 0 else (m, hi)
    for j in range(52, 0, -4):
        g = math.ceil(hi * 2 ** j) / 2 ** j; m = mg(g)
        if m > 0:
            b = mg(g - 2.0 ** -j)
            return dict(g=g, j=j, margin=m.str(8), margin_notch_below=b.str(8), notch_below_negative=bool(b < 0), margin_above_u=bool(m > arb(2) ** -53))
    return None


def finish(name, S_f, t_f, Qup, psi, c_low, c_high, mlist, extra, slope):
    ctx.prec = 256; S = arb(S_f); t = arb(t_f); PI = arb.pi(); tail = F.tail_of(S, psi, X, PI); Qbar = Qup + tail
    a_closed = arb.const_euler() + PI / 2 + 3 * arb(2).log(); A, k = F.bracket('fine', S, c_low(t), c_high(t), a_closed, PI)
    dens = S / (2 * PI.sqrt()) * (A - 2 * Qbar); Uu, Ul = C.U_mv(S, t, 0., .5, arb(2) ** -53)
    zs = F.zero_side(S, t, c_high(t), PI); rows = []; prev = None
    assert t_f + S_f / math.sqrt(2) < 6
    for m in mlist:
        T = time.time(); env = Env(S_f, m); ctx.prec = 256
        r = solve(margin_fn(env, t_f, dens, Uu, zs), t_f, S_f)
        r.update(m=m, table_duration=round(env.t_table), gain=None if prev is None else prev - r['g'], first_lobe_cond=bool(arb(r['g']) - t >= S / arb(2).sqrt()), lam_L=float(env.lam_L.mid()), yL=env.yL, peak_lobe=env.peak_up.str(25), peak_gap=(env.peak_up - env.peak_low).str(5), peak_y=env.peak_y, peak_d=env.peak_d, y_on_plateau=bool(arb(r['g']) - t < arb(env.peak_y) if env.peak_y else False), hat_g_minus_t=float(env.hat((arb(r['g']) - t).upper()).mid()))
        if slope:
            ctx.prec = 256; g = arb(r['g']); e1 = env.hat((g - t).upper()) + env.hat((g + t).upper()); e2 = env.integ((g - t).upper()) + env.integ((g + t).upper())
            gain = S / (2 * PI.sqrt()) * (1 - arb(k).erfc()); cost = 2 * (zs['A_'] + zs['B_'] / arb(H).log()) * e1 + e2 / (2 * PI) + zs['Rc']
            r.update(slope_gain=gain.str(10), slope_cost=cost.str(10), slope_ok=bool(gain > cost))
        rows.append(r); prev = r['g']; print(name, r, flush=True)
        out = dict(name=name, X=X, S=S_f, t=t_f, Q_head=Qup.str(30), tail=tail.str(30), A=A.str(30), density=dens.str(30), kappa=k, U=Uu.str(30), Y=zs['Y'], R=zs['R'].str(8), a_closed=a_closed.str(25), rows=rows, **extra)
        (HERE / f'cert_weights_{name}.json').write_text(json.dumps(out, indent=1), encoding='utf-8')


def run_w(name, S_f, t_f, nproc, k, J, mlist):
    t0 = time.time(); r = LW / 2 ** (k + 1); anchors = [r * (2 * i + 1) for i in range(2 ** k)]
    pa = [anchors[i::nproc] for i in range(nproc)]
    with mp.get_context('spawn').Pool(nproc) as pool:
        res = pool.map(C.worker, [(X, S_f, t_f, pa[i], J, i == 0) for i in range(nproc)])
    ctx.prec = 192
    M = arb(res[0][1]); psi = arb(res[0][2]); fact = arb(1)
    for j in range(1, J + 2):
        fact *= j
    rem = M * arb(r) ** (J + 1) / fact
    pieces = []; where = []
    for i in range(nproc):
        for x, co in zip(pa[i], res[i][0]):
            pieces.append(C.Piece([arb(s) for s in co])); where.append(x)
    up, low, ip, ev, wid = C.sup_pieces(pieces, r, arb(2) ** -53)
    print(name, 'sup', up.str(20), 'low', low.str(20), 'remainder', rem.str(5), rem < arb(2) ** -53, round(time.time() - t0), flush=True)
    (HERE / f'cert_weights_{name}_sums.json').write_text(json.dumps(dict(S=S_f, t=t_f, k=k, J=J, Q=(arb(up) + rem).str(40), psi=psi.str(40), remainder=rem.str(8), low=low.str(25)), indent=1), encoding='utf-8')
    finish(name, S_f, t_f, arb(up) + rem, psi, lambda t: arb(H) - t, lambda t: arb(H) + LW + t, mlist, dict(k=k, J=J, r=r, remainder=rem.str(8), remainder_below_u=bool(rem < arb(2) ** -53), sup_low=low.str(25), sup_gap=(up - low).str(5), anchor=where[ip], sums_duration=round(time.time() - t0)), False)


def run_z(name, S_f, t_f, mlist):
    head, psi = F.Bt_head(X, S_f, t_f); ctx.prec = 256
    finish(name, S_f, t_f, head, psi, lambda t: arb(H) - t, lambda t: arb(H) + t, mlist, {}, True)


def run_r(name, mlist):
    d = json.loads((HERE / f'cert_weights_{name}_sums.json').read_text(encoding='utf-8'))
    ctx.prec = 256
    finish(name, d['S'], d['t'], arb(d['Q']), arb(d['psi']), lambda t: arb(H) - t, lambda t: arb(H) + LW + t, mlist, dict(k=d['k'], J=d['J'], remainder=d['remainder'], sup_low=d['low'], remainder_below_u=True), False)


if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'r':
        run_r(sys.argv[2], [int(x) for x in sys.argv[3].split(',')]); sys.exit()
    if m == 'w':
        run_w(sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6]), int(sys.argv[7]), [int(x) for x in sys.argv[8].split(',')])
    else:
        run_z(sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), [int(x) for x in sys.argv[5].split(',')])
