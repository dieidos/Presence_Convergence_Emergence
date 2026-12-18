"""Overnight certificates, in balls: second-order envelope of the exact weight, laws for every number that was still posed.
Generic: weight 'hat' or 'phi', head 'w' (window, Taylor) or 'z' (absolute sum), 'u' (one chosen centre, window), deviation cell a, height T."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import heapq, json, math, multiprocessing as mp, sys, time
from pathlib import Path
from flint import arb, acb, ctx
import cert_laws as C
HERE = Path(__file__).parent; H = C.H; X = 10 ** 8; LW = 10.
PR = 192


def u_():
    return arb(2) ** -53


class Env2:
    """Non-increasing majorant hat of w, with an integral exact to second order in the cell width 2^-m."""

    def __init__(self, S_f, m):
        ctx.prec = PR
        self.S_f = S_f; self.S = arb(S_f); self.S2 = self.S * self.S; self.S4 = self.S2 * self.S2; self.m = m; self.dy = 2.0 ** -m
        self.PI = arb.pi(); self.s2 = S_f * S_f; self.yL = 3 * math.pi * self.s2 / 2
        S = self.S
        # Y_c, closed form from u: beyond it the article's bound and its integral are below u
        self.Yc = float(((arb('0.25') + self.S2 * (u_().log() * -1)).sqrt()).upper()) + self.dy
        i0 = math.floor(self.yL / self.dy); n = math.ceil(self.Yc / self.dy) - i0; self.i0 = i0; self.n = n
        self.peak_up, self.peak_low, self.peak_y, self.peak_d = self.lobe_peak()
        yc_ = arb((i0 + n) * self.dy)
        self.hat_n = [None] * (n + 1); self.cum = [None] * (n + 1)
        self.hat_n[n] = ((arb('0.25') - yc_ ** 2) / self.S2).exp().upper()
        self.cum[n] = (1 / (4 * self.S2)).exp() * S * self.PI.sqrt() / 2 * (yc_ / S).erfc()
        self.stats = dict(trapezoid=0, midpoint=0, plateau=0, gauss=0, fallback=0)
        t0 = time.time()
        for i in range(n - 1, -1, -1):
            h, I = self.cell((i0 + i) * self.dy, (i0 + i + 1) * self.dy, self.hat_n[i + 1])
            self.hat_n[i] = h; self.cum[i] = self.cum[i + 1] + I
        self.t_table = time.time() - t0

    def gauss(self, y):
        return (-(y * y) / self.S2).exp()

    def gint(self, a, b):
        return self.S * self.PI.sqrt() / 2 * ((a / self.S).erfc() - (b / self.S).erfc())

    def lobes_open(self, y):
        """k >= 1 whose positive arc is reached for d < 1/2, at y (float upper)."""
        v = y / self.s2; k = 1; out = []
        while (4 * k - 1) * math.pi / 2 < v * (1 + 1e-12):
            out.append(k); k += 1
        return out

    def node_k(self, y_f, k):
        """Upper bound of lobe k at the exact point y (lemma, point 3): boundary value, or concavity bound at a Newton point."""
        y = arb(y_f); c_ = 4 * y * y / self.S4 - 2 / self.S2; vh = y / self.S2; arc = vh - 2 * self.PI * k
        if arc.upper() < self.PI / 2 and arc.lower() > -self.PI / 2 and ((1 - 2 * y * arc.tan()) / self.S2).lower() > 0:
            val = ((arb('0.25') - y * y) / self.S2).exp() * vh.cos()
        else:
            d = min(.5, 2 * math.pi * k * self.s2 / (2 * y_f))
            for _ in range(6):
                G = 2 * y_f * d / self.s2 - 2 * math.pi * k - math.atan(d / y_f)
                Gp = 2 * y_f / self.s2 - y_f / (y_f * y_f + d * d)
                d = min(.5, d - G / Gp)
            da = arb(d); vv = 2 * y * da / self.S2
            cc = vv.cos()
            if cc.lower() <= 0:
                return arb(0)
            L = (da * da - y * y) / self.S2 + cc.log(); Lp = 2 * da / self.S2 - 2 * y / self.S2 * vv.tan()
            val = (L + Lp * Lp / (2 * c_)).exp()
        return val.upper() if val.upper() > 0 else arb(0)

    def node(self, y_f):
        best = arb(0)
        for k in self.lobes_open(y_f):
            best = max_a(best, self.node_k(y_f, k))
        return best

    def classify(self, u, v, k):
        """Lobe k on the cell: decreasing, convex, concave, and an upper bound on the whole cell (mean-value form)."""
        yb = arb((u + v) / 2, (v - u) / 2); S2 = self.S2; S4 = self.S4; vh = yb / S2; arc = vh - 2 * self.PI * k; rad = arb(0, (v - u) / 2); mid = (u + v) / 2
        if arc.lower() < -self.PI / 2 and arc.upper() > -self.PI / 2:      # opening inside the cell: F is small and bounded by its ball
            E = ((arb('0.25') - yb * yb) / S2).exp()
            return dict(dec=False, conv=False, conc=False, up=max_a((E * vh.cos()).upper(), arb(0)))
        if arc.upper() < self.PI / 2 and arc.lower() > -self.PI / 2:
            sl = (1 - 2 * yb * arc.tan()) / S2
        else:
            sl = arb(-1)
        if sl.lower() > 0:           # boundary branch F(y) = e^{(1/4 - y^2)/S^2} cos(y/S^2)
            E = ((arb('0.25') - yb * yb) / S2).exp(); c, s = vh.cos(), vh.sin()
            F1 = E * (-2 * yb / S2 * c - s / S2)
            F2 = E * ((4 * yb * yb / S4 - 2 / S2 - 1 / S4) * c + 4 * yb / S4 * s)
            ym = arb(mid); Fm = ((arb('0.25') - ym * ym) / S2).exp() * (ym / S2).cos()
            return dict(dec=F1.upper() < 0, conv=F2.lower() > 0, conc=F2.upper() < 0, up=(Fm + F1 * rad).upper())
        th = 2 * self.PI * k
        dl = th * S2 / (2 * arb(v)); dh = (th + (1 / (2 * arb(u))).atan()) * S2 / (2 * arb(u)); db = arb((dl + dh) / 2).union(dl).union(dh)
        if db.upper() > .5:
            db = db.intersection(arb(0, .5)) if False else arb((db.lower() + arb('0.5')) / 2).union(db.lower()).union(arb('0.5'))
        ph = 2 * yb * db / S2; E = ((db * db - yb * yb) / S2).exp(); c, s = ph.cos(), ph.sin()
        f1 = E * (-2 * yb / S2 * c - 2 * db / S2 * s)
        f2 = E * ((4 * yb * yb / S4 - 2 / S2 - 4 * db * db / S4) * c + 8 * yb * db / S4 * s)
        # w is the sup over db of f(., d), since the maximiser stays in db on both branches: decrease and
        # convexity follow from f_y, f_yy on db, also on the cell where the branch changes
        up = self.node_k(mid, k) + (f1 * rad).upper()
        return dict(dec=f1.upper() < 0, conv=f2.lower() > 0, conc=False, up=up)

    def cell(self, u, v, hat_v):
        au, av = arb(u), arb(v); gu = self.gauss(au).upper(); gvl = self.gauss(av).lower(); gv = self.gauss(av).upper(); dy = av - au
        floor = max_a(hat_v, gvl); act = []
        for k in self.lobes_open(v):
            c = self.classify(u, v, k)
            if c['up'] > floor:
                act.append((k, c))
        if not act:
            if hat_v >= gu:
                self.stats['plateau'] += 1
                return hat_v, dy * hat_v
            if hat_v <= gvl:
                self.stats['gauss'] += 1
                return gu, self.gint(au, av)
            yc = self.S * (-(hat_v.log())).sqrt()
            self.stats['gauss'] += 1
            return gu, self.gint(au, yc) + (av - yc) * hat_v
        if all(c['dec'] for _, c in act):
            nu = arb(0); nv = arb(0)
            for k, c in act:
                nu = max_a(nu, self.node_k(u, k)); nv = max_a(nv, self.node_k(v, k))
            h = max_a(max_a(nu, gu), hat_v)
            if hat_v <= max_a(nv, gv):
                if all(c['conv'] for _, c in act):
                    self.stats['trapezoid'] += 1
                    return h, dy * (h + hat_v) / 2
                if len(act) == 1 and act[0][1]['conc'] and gu <= nv:
                    self.stats['midpoint'] += 1
                    return h, dy * self.node_k((u + v) / 2, act[0][0])
            self.stats['fallback'] += 1
            return h, dy * h
        up = arb(0)
        for _, c in act:
            up = max_a(up, c['up'])
        h = max_a(max_a(hat_v, gu), up if up <= self.peak_up else self.peak_up)
        self.stats['fallback'] += 1
        return h, dy * h

    def lobe_peak(self):
        S2 = self.S2; vmin = 3 * self.PI / 2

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
        low = arb(0); heap = []; n_ = 0; best = (None, None); ny = 2 ** 6
        for i in range(ny):
            a = self.yL + (self.Yc - self.yL) * i / ny; b = self.yL + (self.Yc - self.yL) * (i + 1) / ny
            up = box(a, b, 0., .5)
            if up is not None:
                heapq.heappush(heap, (-float(up), n_, a, b, 0., .5, up)); n_ += 1
        while heap:
            _, _, a, b, c, e, up = heapq.heappop(heap)
            for yy, dd in (((a + b) / 2, (c + e) / 2), ((a + b) / 2, e), ((a + b) / 2, c)):
                val = f(arb(yy), arb(dd)).lower()
                if val > low:
                    low = val; best = (yy, dd)
            if up - low < u_():
                top = C.heap_top(up, heap, low)      # the maximum over every active cell, not only the popped one
                if top - low < u_():
                    return top, low, best[0], best[1]
            if b - a >= e - c:
                m = (a + b) / 2; kids = ((a, m, c, e), (m, b, c, e))
            else:
                m = (c + e) / 2; kids = ((a, b, c, m), (a, b, m, e))
            for k_ in kids:
                w = box(*k_)
                if w is not None and w > low:
                    heapq.heappush(heap, (-float(w), n_, *k_, w)); n_ += 1
        return low, low, best[0], best[1]

    def hat(self, y0):
        """y0: arb exact or ball; upper bound of hat there."""
        y = float(y0.upper()); yl = y0.lower(); g = self.gauss(yl).upper()
        if y >= (self.i0 + self.n) * self.dy:
            return ((arb('0.25') - yl * yl) / self.S2).exp().upper()
        if y <= self.peak_y:
            return max_a(g, self.peak_up)
        i = math.floor(y / self.dy) - self.i0; i = max(i, 0)
        return max_a(g, max_a(self.hat_n[i + 1], self.node(y) if self.lobes_open(y) else arb(0)))

    def integ(self, y0):
        y = float(y0.upper()); yl = y0.lower(); S = self.S; yb = (self.i0) * self.dy
        if y >= (self.i0 + self.n) * self.dy:
            return (1 / (4 * self.S2)).exp() * S * self.PI.sqrt() / 2 * (yl / S).erfc()
        if y >= yb:
            i = math.floor(y / self.dy) - self.i0; v = (self.i0 + i + 1) * self.dy
            return self.cum[i + 1] + (arb(v) - yl) * self.hat(y0)
        L = self.peak_up; hb = self.hat_n[0]
        if hb <= self.gauss(arb(yb)).upper():      # the Gaussian dominates up to the first cell
            return self.cum[0] + self.gint(yl, arb(yb))
        yc = S * (-(hb.log())).sqrt()
        if yc.lower() >= arb(yb):
            return self.cum[0] + self.gint(yl, arb(yb))
        if yl < yc and yc.upper() < arb(yb):
            return self.cum[0] + self.gint(yl, yc) + (arb(yb) - yc) * hb
        return self.cum[0] + (arb(yb) - yl) * max_a(self.gauss(yl).upper(), hb)


def max_a(a, b):
    return a if a >= b else b


class EnvPhi:
    """The article's bound, for the same interface."""

    def __init__(self, S_f):
        ctx.prec = PR; self.S = arb(S_f); self.S2 = self.S * self.S; self.PI = arb.pi()

    def hat(self, y0):
        return ((arb('0.25') - y0.lower() ** 2) / self.S2).exp().upper()

    def integ(self, y0):
        return (1 / (4 * self.S2)).exp() * self.S * self.PI.sqrt() / 2 * (y0.lower() / self.S).erfc()


def theta_D(T, PI):
    """Law for D: sup of theta'/pi up to T, by the growth of Re psi(1/4 + iy) in y: no 1/T, no rounding."""
    return (acb(arb('0.25'), T / 2).digamma().real - PI.log()) / (2 * PI)


def E_of(T):
    Lg = T.log(); return arb('0.112') * Lg + arb('0.278') * Lg.log() + arb('2.51')


def R_law(S, c, Y, PI):
    """Zeros beyond distance Y from a centre, by unit slices, each slice counted by the law itself: 4 slices (both signs of the ordinate,
    both sides) of at most D + 2E + 1 zeros. Series stopped when its term is below u, remainder bounded by the ratio."""
    tot = arb(0); j = 0; last = None
    while True:
        Tj = c + Y + j + 1
        cnt = theta_D(Tj, PI) + 2 * E_of(Tj) + 1
        term = 4 * cnt * ((arb('0.25') - (arb(Y) + j) ** 2) / (S * S)).exp(); tot += term
        if j >= 1 and term < u_() * u_():
            ratio = term / last
            assert ratio < arb('0.5')
            return tot + term * ratio / (1 - ratio) * 2
        last = term; j += 1


def tail_of(S, psi, PI):
    LX = arb(X).log(); x = arb(X); th = arb(4).log() * (1 + LX / arb(2).log() / x.sqrt())
    al = S * S / 4; u0 = 1 / (S * S); f = x.rsqrt() * (-(al * LX * LX)).exp()
    I0 = (PI / al).sqrt() / 2 * (al.sqrt() * (LX - u0)).erfc() * (1 / (4 * S * S)).exp()
    return -psi * f + th * (x * f + I0)


def fine_bracket(S, c_low, T0, PI):
    a = arb.const_euler() + PI / 2 + 3 * arb(2).log(); A0 = (T0 / (2 * PI)).log(); k = 1
    while True:
        x = c_low - k * S; loss = ((x / 2).log() - 1 / x + a + 1) * arb(k).erfc()
        if loss < 2 * u_() * A0:
            break
        k += 1
    poles = 4 * PI.sqrt() / S * ((arb('0.25') - c_low ** 2) / (S * S)).exp()
    return (x / (2 * PI)).log() - 1 / x - loss - poles, k


def U_mv(S, t, a):
    return C.U_mv(S, t, a, .5, u_())


def certify(name, S_f, t_f, a, Qup, psi, T0, Lw, weight, mlist, slope, extra):
    ctx.prec = 256
    S = arb(S_f); t = arb(t_f); PI = arb.pi(); T0a = arb(T0); tail = tail_of(S, psi, PI); Qbar = Qup + tail; clow = T0a - t; chigh = T0a + Lw + t
    A, k = fine_bracket(S, clow, T0a, PI); dens = S / (2 * PI.sqrt()) * (A - 2 * Qbar); Uu, Ul = U_mv(S, t, a)
    Y = 1
    while not R_law(S, chigh, Y, PI) < 2 * u_():
        Y += 1
    R = R_law(S, chigh, Y, PI); TT = chigh + Y; Eb = E_of(TT); D = theta_D(TT, PI)
    rows = []; prevI = None; envs = [EnvPhi(S_f)] if weight == 'phi' else None
    for m in (mlist if weight == 'hat' else [None]):
        t1 = time.time(); ctx.prec = 256
        env = envs[0] if weight == 'phi' else Env2(S_f, m)
        ctx.prec = 256

        def parts(g):
            ag = arb(g); tot = arb(0); ints = arb(0)
            for y in (ag - t, ag + t):
                tot += (2 * Eb + 1) * env.hat(y); ints += env.integ(y)
            return tot + D * ints, ints

        def mg(g):
            return dens - Uu - parts(g)[0] - R
        lo, hi = t_f + S_f / math.sqrt(2), 6.
        if not mg(hi) > 0:
            rows.append(dict(m=m, g=None)); continue
        if mg(lo) > 0:
            hi = lo; at_bound = True
        else:
            at_bound = False
            for _ in range(80):
                c_ = (lo + hi) / 2
                lo, hi = (lo, c_) if mg(c_) > 0 else (c_, hi)
        # stopping rule: the gain of the last doubling, in margin units, must fall below the certified margin at g
        Ig = parts(hi)[1]; gain_I = None if prevI is None else abs(float((prevI - Ig).mid())); prevI = Ig
        eps = arb(0) if gain_I is None else D * arb(gain_I)
        g = None
        for j in range(52, 0, -2):
            c_ = math.ceil(hi * 2 ** j) / 2 ** j
            mc = mg(c_)
            if mc > eps:
                g = c_; below = mg(c_ - 2.0 ** -j); break
        r = dict(m=m, g=g, j=j, margin=mc.str(8), margin_notch_below=below.str(8), notch_below_negative=bool(below < 0), gain_I=gain_I, rule_held=bool(gain_I is not None and mc > eps), g_raw=hi, duration=round(time.time() - t1), at_edge_S_sqrt2=at_bound, lobe_cond=bool(arb(g) - t >= S / arb(2).sqrt()))
        if weight == 'hat':
            r.update(peak=env.peak_up.str(20), peak_y=env.peak_y, peak_d=env.peak_d, cells=env.n, stats=env.stats)
        if slope:
            ag = arb(g); e1 = sum((env.hat(y) for y in (ag - t, ag + t)), arb(0)); e2 = sum((env.integ(y) for y in (ag - t, ag + t)), arb(0))
            gain = S / (2 * PI.sqrt()) * (1 - arb(k).erfc()); cost = 2 * (arb('0.112') + arb('0.278') / T0a.log()) * e1 + e2 / (2 * PI) + 4 * sum((((arb('0.25') - (arb(Y) + j_) ** 2) / (S * S)).exp() for j_ in range(0, 40)), arb(0))
            r.update(slope_gain=gain.str(10), slope_cost=cost.str(10), slope_ok=bool(gain > cost))
        rows.append(r); print(name, {x: r[x] for x in ('m', 'g', 'j', 'margin', 'margin_notch_below', 'gain_I', 'rule_held', 'duration')}, flush=True)
        out = dict(name=name, weight=weight, X=X, S=S_f, t=t_f, a=a, T=str(T0), L=Lw, Q_head=Qup.str(30), tail=tail.str(30), A=A.str(30), density=dens.str(30), kappa=k, U=Uu.str(30), Y=Y, R=R.str(8), D=D.str(25), rows=rows, **extra)
        (HERE.parent / 'overnight').mkdir(exist_ok=True)
        (HERE.parent / 'overnight' / f'{name}.json').write_text(json.dumps(out, indent=1), encoding='utf-8')
    return rows


def head_z(S_f, t_f):
    from window_shared import lambda_terms
    ctx.prec = PR
    S = arb(S_f); t = arb(t_f); q = S * S / 4; h = arb(0); psi = arb(0)
    n, p = lambda_terms(X)
    for a, b in zip(n.tolist(), p.tolist()):
        ln = arb(a).log(); lam = ln if a == b else arb(b).log()
        h += lam * arb(a).rsqrt() * (-(q * ln * ln)).exp() * abs((t * ln).cos()); psi += lam
    return h, psi


def plan_J(S_f):
    """V4, V20: smallest J with remainder below u, and the cut of least estimated cost, on measured operation times."""
    from window_shared import phases
    import numpy as np
    n, L, Lam, ph, rad = phases(X); w = Lam / np.sqrt(n.astype(float)) * np.exp(-(S_f * L) ** 2 / 4); Lm = float(L.max())
    logM = [None] + [math.log(float((w * (L / Lm) ** j).sum())) + j * math.log(Lm) for j in range(1, 400)]
    best = None
    for k in range(0, 7):
        r = LW / 2 ** (k + 1); J = 1
        while logM[J + 1] + (J + 1) * math.log(r) - math.lgamma(J + 2) >= -53 * math.log(2):
            J += 1
        cost = 2 ** k * (2.5 + (J + 1) * .95) + (J + 1) * 1.
        if best is None or cost < best[0]:
            best = (cost, k, J)
    return best[1], best[2]


def head_w(S_f, t_f, nproc, name):
    f = HERE.parent / 'overnight' / f'sums_{name}.json'
    if f.exists():
        d = json.loads(f.read_text(encoding='utf-8')); ctx.prec = 256
        if d['S'] == S_f and d['t'] == t_f:
            return arb(d['Q']), arb(d['psi']), d['extra']
    k, J = plan_J(S_f); r = LW / 2 ** (k + 1); anchors = [r * (2 * i + 1) for i in range(2 ** k)]; t0 = time.time()
    pa = [anchors[i::nproc] for i in range(nproc)]; pa = [p for p in pa if p]
    with mp.get_context('spawn').Pool(len(pa)) as pool:
        res = pool.map(C.worker, [(X, S_f, t_f, pa[i], J, i == 0) for i in range(len(pa))])
    ctx.prec = PR
    M = arb(res[0][1]); psi = arb(res[0][2]); fact = arb(1)
    for j in range(1, J + 2):
        fact *= j
    rem = M * arb(r) ** (J + 1) / fact; pieces = []; where = []
    for i in range(len(pa)):
        for x, co in zip(pa[i], res[i][0]):
            pieces.append(C.Piece([arb(s) for s in co])); where.append(x)
    up, low, ip, ev, wid = C.sup_pieces(pieces, r, u_())
    extra = dict(k=k, J=J, r=r, remainder=rem.str(8), remainder_below_u=bool(rem < u_()), sup_low=low.str(25), sup_gap=(up - low).str(5), sup_below_u=bool(up - low < u_()), anchor=where[ip], sums_duration=round(time.time() - t0))
    (HERE.parent / 'overnight').mkdir(exist_ok=True)
    f.write_text(json.dumps(dict(S=S_f, t=t_f, Q=(arb(up) + rem).str(45), psi=psi.str(45), extra=extra), indent=1), encoding='utf-8')
    ctx.prec = 256
    return arb(up) + rem, psi, extra


def head_u(S_f, t_f):
    """One chosen centre: sup over x1 in the window of min(P(x1 - t), P(x1 + t)), in balls. t dyadic, so the shifted anchors are exact."""
    k, J = plan_J(S_f); r = LW / 2 ** (k + 1); taus = [r * (2 * i + 1) for i in range(2 ** k)]; t0 = time.time()
    anchors = [x - t_f for x in taus] + [x + t_f for x in taus]
    for x in taus:
        assert (x - t_f) + t_f == x and (x + t_f) - t_f == x
    res = C.worker((X, S_f, 0., anchors, J, True))
    ctx.prec = PR
    M = arb(res[1]); psi = arb(res[2]); fact = arb(1)
    for j in range(1, J + 2):
        fact *= j
    rem = M * arb(r) ** (J + 1) / fact; n = len(taus)
    pm = [C.Piece([arb(s) for s in co]) for co in res[0][:n]]; pp = [C.Piece([arb(s) for s in co]) for co in res[0][n:]]
    low = arb(-1000); heap = []; c_ = 0; where = None
    for i in range(n):
        for lo, hi in ((-r, 0.), (0., r)):
            up = min_a(pm[i].box(lo, hi), pp[i].box(lo, hi)); heapq.heappush(heap, (-float(up), c_, i, lo, hi, up)); c_ += 1
    while True:
        _, _, i, lo, hi, up = heapq.heappop(heap); m = (lo + hi) / 2; am = arb(m)
        v = min_a(pm[i].at(am).lower(), pp[i].at(am).lower())
        if v > low:
            low = v; where = taus[i] + m
        if up - low < u_() or hi - lo < 2.0 ** -52:
            top = C.heap_top(up, heap, low)      # the maximum over every active cell, not only the popped one
            if top - low < u_() or hi - lo < 2.0 ** -52:
                up = top
                break
        for a_, b_ in ((lo, m), (m, hi)):
            w = min_a(pm[i].box(a_, b_), pp[i].box(a_, b_))
            if w > low:
                heapq.heappush(heap, (-float(w), c_, i, a_, b_, w)); c_ += 1
    extra = dict(form='one centre', k=k, J=J, r=r, remainder=rem.str(8), remainder_below_u=bool(rem < u_()), sup_low=low.str(25), sup_gap=(up - low).str(5), at_x1=where, sums_duration=round(time.time() - t0))
    ctx.prec = 256
    return arb(up) + rem, psi, extra


def min_a(a, b):
    return a if a <= b else b


if __name__ == '__main__':
    if sys.argv[1] == 'u':
        # lib_overnight.py u name S t a mlist; both weights
        name, S_f, t_f, a, ml = sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), [int(x) for x in sys.argv[6].split(',')]
        Q, psi, ex = head_u(S_f, t_f)
        certify(name + '_hat', S_f, t_f, a, Q, psi, H, LW, 'hat', ml, False, ex)
        certify(name + '_phi', S_f, t_f, a, Q, psi, H, LW, 'phi', ml, False, ex)
        print('END', flush=True); sys.exit()
    # usage: lib_overnight.py w|z name S t a weight mlist [T] [nproc]
    mode, name, S_f, t_f, a, weight, ml = sys.argv[1], sys.argv[2], float(sys.argv[3]), float(sys.argv[4]), float(sys.argv[5]), sys.argv[6], [int(x) for x in sys.argv[7].split(',')]
    T0 = int(float(sys.argv[8])) if len(sys.argv) > 8 and sys.argv[8] != 'H' else H
    if len(sys.argv) > 8 and sys.argv[8] != 'H' and 'e' in sys.argv[8]:
        T0 = 10 ** int(sys.argv[8].split('e')[1])
    nproc = int(sys.argv[9]) if len(sys.argv) > 9 else 1
    if mode == 'z':
        h, psi = head_z(S_f, t_f); ctx.prec = 256
        certify(name, S_f, t_f, a, h, psi, T0, 0, weight, ml, True, {})
    else:
        Q, psi, ex = head_w(S_f, t_f, nproc, name)
        certify(name, S_f, t_f, a, Q, psi, H, LW, weight, ml, False, ex)
    print('END', flush=True)
