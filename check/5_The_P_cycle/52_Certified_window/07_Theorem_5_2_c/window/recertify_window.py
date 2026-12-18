"""Final certificates in balls, fine bracket and old bracket.
  recertify_window.py w NAME X S t a nproc k J     g_w on x1 in [H, H + 10], mean of the two centres
  recertify_window.py zero NAME X S t              g0 on x1 >= H, absolute sum B-tilde, slope checked
  recertify_window.py resume SRC NAME X            the end of the computation again, from the head stored in cert_laws_SRC.json
Writes cert_laws_NAME.json."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, math, multiprocessing as mp, sys, time
from pathlib import Path
from flint import arb, acb, ctx
import cert_laws as C
HERE = Path(__file__).parent
H = C.H; LW = 10.; U_ = arb(2) ** -53


def a_upper(n):
    a = arb(0)
    for i in range(n):
        y = arb((2 * i + 1) / (2 * n), 1 / (2 * n)); v = abs(acb(arb('0.25'), y).digamma().real)
        if v.upper() > a.upper():
            a = v.upper()
    return a


def fine_loss(a, k, S, c, PI):
    x = c - k * S
    return ((x / 2).log() - 1 / x + a + 1) * arb(k).erfc()


def a_doubling(S, c, PI):
    """V2: doubling until its gain on the loss term is below u. Returns (a, n, kappa)."""
    A0 = (arb(H) / (2 * PI)).log(); n = 1; prev = None
    while True:
        a = a_upper(n); k = 1
        while not fine_loss(a, k, S, c, PI) < 2 * U_ * A0:
            k += 1
        if prev is not None and (prev - a) * arb(k).erfc() < U_:
            return a, n, k
        prev = a; n *= 2


def bracket(kind, S, c_low, c_high, a, PI):
    """Bracket without the prime sum, at the lowest centre; the loss of the old one is taken at the highest."""
    A0 = (arb(H) / (2 * PI)).log(); k = 1
    if kind == 'fine':
        while not fine_loss(a, k, S, c_low, PI) < 2 * U_ * A0:
            k += 1
        x = c_low - k * S
        A = (x / (2 * PI)).log() - 1 / x - ((x / 2).log() - 1 / x + a + 1) * arb(k).erfc()
    else:
        while not C.eps_of(a, k, S, c_high, PI) < 2 * U_ * A0:
            k += 1
        x = c_low - k * S
        A = (x / (2 * PI)).log() - 2 / x - C.eps_of(a, k, S, c_high, PI)
    poles = 4 * PI.sqrt() / S * ((arb('0.25') - c_low ** 2) / (S * S)).exp()
    return A - poles, k


def tail_of(S, psi, X, PI):
    LX = arb(X).log(); x = arb(X); th = arb(4).log() * (1 + LX / arb(2).log() / x.sqrt())
    al = S * S / 4; u0 = 1 / (S * S); f = x.rsqrt() * (-(al * LX * LX)).exp()
    I0 = (PI / al).sqrt() / 2 * (al.sqrt() * (LX - u0)).erfc() * (1 / (4 * S * S)).exp()
    return -psi * f + th * (x * f + I0)


def zero_side(S, t, cmax, PI):
    A_, B_, E_ = arb('0.112'), arb('0.278'), arb('2.51')

    def Rof(Y, full=True):
        tot = arb(0); j = 0; lc = (2 * cmax).log()
        while True:
            pref = 4 * (lc + arb(1 + j).log() + 8) if full else arb(4)
            term = pref * ((arb('0.25') - (arb(Y) + j) ** 2) / (S * S)).exp(); tot += term
            if j > 2 and term < arb(2) ** -200 * tot:
                return tot
            j += 1
    Y = 1
    while not Rof(Y) < 2 * U_:
        Y += 1
    R = Rof(Y); TT = cmax + Y; Lg = TT.log(); Eb = A_ * Lg + B_ * Lg.log() + E_; D = (Lg - (2 * PI).log()) / (2 * PI) + 1 / TT

    def e12(g):
        g = arb(g)
        e1 = sum((((arb('0.25') - y * y) / (S * S)).exp() for y in (g - t, g + t)), arb(0))
        e2 = sum(((1 / (4 * S * S)).exp() * S * PI.sqrt() / 2 * (y / S).erfc() for y in (g - t, g + t)), arb(0))
        return e1, e2
    return dict(Y=Y, R=R, Eb=Eb, D=D, e12=e12, Rc=Rof(Y, False), A_=A_, B_=B_)


def solve(dens, U, zs, t_f):
    def mg(g):
        e1, e2 = zs['e12'](g)
        return dens - U - (2 * zs['Eb'] + 1) * e1 - zs['D'] * e2 - zs['R']
    lo, hi = t_f + 1e-9, 14.
    for _ in range(70):
        m = (lo + hi) / 2
        lo, hi = (lo, m) if mg(m) > 0 else (m, hi)
    for j in range(52, 0, -4):
        g = math.ceil(hi * 2 ** j) / 2 ** j; m = mg(g)
        if m > 0:
            b = mg(g - 2.0 ** -j)
            return dict(g=g, j=j, margin=m.str(8), margin_above_u=bool(m > U_), margin_notch_below=b.str(8), notch_below_negative=bool(b < 0))
    return dict(g=None)


def finish(name, S_f, t_f, a, Qup, psi, X, c_low, c_high, extra, slope=False):
    ctx.prec = 256
    S = arb(S_f); t = arb(t_f); PI = arb.pi(); tail = tail_of(S, psi, X, PI); Qbar = Qup + tail
    a2000 = a_upper(2000)
    a_closed = arb.const_euler() + PI / 2 + 3 * arb(2).log()      # |psi(1/4)|, closed form
    check_closed = (acb(arb('0.25')).digamma().real + a_closed)
    Uu, Ul = C.U_mv(S, t, a, .5, U_)
    zs = zero_side(S, t, c_high(t), PI); res = {}
    for kind, av, tag in (('fine', a_closed, 'fine'), ('fine', a2000, 'fine_a2000'), ('old', a_closed, 'old')):
        A, k = bracket(kind, S, c_low(t), c_high(t), av, PI)
        dens = S / (2 * PI.sqrt()) * (A - 2 * Qbar)
        res[tag] = dict(kappa=k, A=A.str(30), density=dens.str(30), **solve(dens, Uu, zs, t_f))
        res[tag]['_A'] = A
        print(name, tag, {x: y for x, y in res[tag].items() if x in ('g', 'j', 'margin', 'margin_notch_below', 'kappa')}, flush=True)
    out = dict(name=name, X=X, S=S_f, t=t_f, a=a, Q_head=Qup.str(30), tail=tail.str(30), U=Uu.str(30), U_gap=(Uu - Ul).str(5), Y=zs['Y'], R=zs['R'].str(8), a_closed=a_closed.str(25), check_psi_quarter=check_closed.str(5), a_2000=a2000.str(25), **extra)
    out['bracket_effect_on_A'] = (res['fine']['_A'] - res['old']['_A']).str(10); out['a2000_effect_on_A'] = (res['fine_a2000']['_A'] - res['fine']['_A']).str(10)
    if slope:
        e1, e2 = zs['e12'](res['fine']['g'])
        gain = S / (2 * PI.sqrt()) * (1 - arb(res['fine']['kappa']).erfc()); cost = 2 * (zs['A_'] + zs['B_'] / arb(H).log()) * e1 + e2 / (2 * PI) + zs['Rc']
        out.update(slope_gain=gain.str(12), slope_cost=cost.str(12), slope_ok=bool(gain > cost))
    for v in res.values():
        v.pop('_A')
    out['results'] = res
    (HERE / f'cert_laws_{name}.json').write_text(json.dumps(out, indent=1), encoding='utf-8')
    print({k: v for k, v in out.items() if k != 'results'}, flush=True)


def run_w(name, X, S_f, t_f, a, nproc, k, J):
    t0 = time.time(); r = LW / 2 ** (k + 1); anchors = [r * (2 * i + 1) for i in range(2 ** k)]
    pa = [anchors[i::nproc] for i in range(nproc)]
    with mp.get_context('spawn').Pool(nproc) as pool:
        res = pool.map(C.worker, [(X, S_f, t_f, pa[i], J, i == 0) for i in range(nproc)])
    print(name, 'sums', round(time.time() - t0), flush=True)
    ctx.prec = 192
    M = arb(res[0][1]); psi = arb(res[0][2]); fact = arb(1)
    for j in range(1, J + 2):
        fact *= j
    rem = M * arb(r) ** (J + 1) / fact
    pieces = []; where = []
    for i in range(nproc):
        for x, co in zip(pa[i], res[i][0]):
            pieces.append(C.Piece([arb(s) for s in co])); where.append(x)
    up, low, ip, ev, wid = C.sup_pieces(pieces, r, U_)
    print(name, 'sup', up.str(25), 'low', low.str(25), 'remainder', rem.str(6), 'below u', rem < U_, 'evals', ev, 'width', wid, round(time.time() - t0), flush=True)
    ctx.prec = 256
    finish(name, S_f, t_f, a, arb(up) + rem, psi, X, lambda t: arb(H) - t, lambda t: arb(H) + LW + t,
           dict(k=k, r=r, J=J, remainder=rem.str(8), remainder_below_u=bool(rem < U_), sup_low=low.str(25), sup_gap=(up - low).str(5), sup_below_u=bool(up - low < U_), anchor=where[ip], final_width=wid, duration=round(time.time() - t0)))


def Bt_head(X, S_f, t_f):
    from window_shared import lambda_terms
    ctx.prec = 192
    S = arb(S_f); t = arb(t_f); q = S * S / 4; head = arb(0); psi = arb(0)
    n, p = lambda_terms(X)
    for a, b in zip(n.tolist(), p.tolist()):
        ln = arb(a).log(); lam = ln if a == b else arb(b).log()
        head += lam * arb(a).rsqrt() * (-(q * ln * ln)).exp() * abs((t * ln).cos()); psi += lam
    return head, psi


def run_zero(name, X, S_f, t_f):
    t0 = time.time(); head, psi = Bt_head(X, S_f, t_f); ctx.prec = 256
    finish(name, S_f, t_f, 0., head, psi, X, lambda t: arb(H) - t, lambda t: arb(H) + t, dict(duration=round(time.time() - t0)), slope=True)


def run_resume(src, name, X):
    d = json.loads((HERE / f'cert_laws_{src}.json').read_text(encoding='utf-8'))
    from window_shared import lambda_terms
    ctx.prec = 192; n, p = lambda_terms(X); psi = arb(0)
    for a, b in zip(n.tolist(), p.tolist()):
        psi += arb(b).log()
    ctx.prec = 256; S_f, t_f = d['S'], d['t']
    keep = {k: d[k] for k in ('k', 'r', 'J', 'remainder', 'remainder_below_u', 'sup_low', 'sup_gap', 'sup_below_u', 'anchor', 'final_width', 'duration') if k in d}
    finish(name, S_f, t_f, d['a'], arb(d['Q_head']), psi, X, lambda t: arb(H) - t, (lambda t: arb(H) + LW + t), keep)


if __name__ == '__main__':
    m = sys.argv[1]
    if m == 'resume':
        run_resume(sys.argv[2], sys.argv[3], int(float(sys.argv[4]))); sys.exit()
    if m == 'w':
        run_w(sys.argv[2], int(float(sys.argv[3])), float(sys.argv[4]), float(sys.argv[5]), float(sys.argv[6]), int(sys.argv[7]), int(sys.argv[8]), int(sys.argv[9]))
    elif m == 'zero':
        run_zero(sys.argv[2], int(float(sys.argv[3])), float(sys.argv[4]), float(sys.argv[5]))
