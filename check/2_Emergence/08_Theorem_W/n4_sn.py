"""S_N in balls, fine bracket. python n4_sn.py S N [procs]
Plan (slices, blocks, s, δ): `cascade_slicing/inferred.py`, read and executed in memory, with no proof decision; enumeration: `certificate_053/enum_cert.exe`.
Build first, next to their sources: `rustc -O enum_cert.rs` (certificate_053/) and `rustc -O cascade.rs` (cascade_slicing/);
the scripts call enum_cert.exe and cascade.exe (elsewhere than Windows: `rustc -O -o enum_cert.exe enum_cert.rs`, same for cascade). Requires python-flint, numpy.
Proof decision, in balls, here:
 1. μ(S), d₁(S), R < 1; 2. B(S) upper bound, fine A_κ, poles; 3. absolute bracket > 0 at C; 4. on each slice [lo, hi]: Σ s_i > d(lo), and each listed cell has a saving > d(lo).
Declared numbers: 2⁻¹¹ added to μ (ulp of H in double); plan and budgets of inferred.py; a_ψ upper bound 66.105 (16 balls)."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import sys, os, json, math, time
sys.dont_write_bytecode = True
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from pathlib import Path
THIS = Path(os.path.abspath(sys.argv[0])).parent
ROOTR = THIS   # 08_Theorem_W/, which holds cascade_slicing/ and certificate_053/
S_IN = float(sys.argv[1]); N_IN = int(float(sys.argv[2])); PROCS = int(sys.argv[3]) if len(sys.argv) > 3 else 1
OPT = sys.argv[4] if len(sys.argv) > 4 else ''


def ball_worker(args):
    """Saving in balls of each listed cell: (js, dk, d_str, nmax). Returns (minimum of the retained saving, max primes, number of failures)."""
    from flint import arb, ctx
    ctx.prec = 256
    js, dk, dup, S_str, PY = args
    S = arb(S_str); q = S * S / 4
    delta = arb(2) ** (-dk)
    dd = arb(dup)
    W = []; L = []
    worst = None; used = 0; bad = []
    M2 = []
    for j in js:
        c0 = arb(j) * delta; sav = arb(0); de = arb(0); m2 = arb(0); i = 0; ok = False
        while i < len(PY):
            if i == len(W):
                l = arb(PY[i]).log(); w = l * arb(PY[i]).rsqrt() * (-(q * l * l)).exp(); W.append(w); L.append(l); M2.append(w * l * l)
            th = c0 * L[i]
            sav += W[i] * (1 - th.cos()); de += W[i] * L[i] * th.sin(); m2 += M2[i]
            i += 1
            out = sav - abs(de) * delta / 2 - m2 * delta * delta / 8
            if out > dd:
                ok = True; break
        used = max(used, i)
        if not ok: bad.append(j)
        lv = float(out.lower())
        if worst is None or lv < worst[0]: worst = (lv, j)
    return worst, used, bad


if __name__ == '__main__':
    t00 = time.time()
    # ---- plan: inferred.py in memory
    INF = ROOTR / 'cascade_slicing' / 'inferred.py'
    src = INF.read_text(encoding='utf-8')
    argv0 = sys.argv
    sys.argv = ['inferred']
    g = {'__name__': 'inf', '__file__': str(INF)}
    exec(compile(src, 'inferred', 'exec'), g)
    sys.argv = argv0
    arb = g['arb']; acb = g['acb']; ctx = g['ctx']; np = g['np']
    # float μ shifted by one ulp of H, so that lo = H − μ stays below the exact H − μ
    mu0 = g['mu_of']
    g['mu_of'] = lambda S: (mu0(S)[0] + 2.0 ** -11, mu0(S)[1])
    CAPT = {}
    eb0 = g['enumerate_block']

    def eb(block, s, jlo, jhi, S_=None, budget=10 ** 9):
        r = eb0(block, s, jlo, jhi, S_=S_, budget=budget)
        CAPT[(block[0], block[-1], s, jlo, jhi)] = r['js']
        return r
    g['enumerate_block'] = eb
    ok, det = g['closes'](S_IN, N_IN)
    print('plan', ok, {k: det.get(k) for k in ('mu', 'd1', 'C', 'deficit', 'nodes', 'budget', 'stop')}, round(time.time() - t00), flush=True)
    res = dict(S=S_IN, N=N_IN, plan_closed=ok, plan=dict(mu=det.get('mu'), d1=det.get('d1'), C=det.get('C'), deficit=det.get('deficit'), nodes=det.get('nodes'), budget=det.get('budget')))
    name = THIS / f'n4_{S_IN}_{N_IN}.json'
    if not ok:
        res['stop'] = str(det.get('stop'))[:500]; res['certified'] = False
        name.write_text(json.dumps(res, indent=1, default=float), encoding='utf-8'); print('not closed', flush=True); sys.exit()
    # ---- balls
    from b_lib import prime_powers
    ctx.prec = 200
    H = 3000175332800; X = 10 ** 8; S = arb(repr(S_IN)); pi = arb.pi(); u = arb(2) ** -53
    a_, b_, e_ = arb('0.112'), arb('0.278'), arb('2.51')
    n, p = prime_powers(X); q = S * S / 4; Bh = arb(0); logp = {}; psi = arb(0)
    for ni, pp in zip(n.tolist(), p.tolist()):
        if ni == pp:
            lp = ln = arb(pp).log()
        else:
            lp = logp.get(pp)
            if lp is None: lp = logp[pp] = arb(pp).log()
            ln = arb(ni).log()
        Bh += lp * arb(ni).rsqrt() * (-(q * ln * ln)).exp(); psi += lp
    LX = arb(X).log(); th = arb(4).log() * (1 + LX / arb(2).log() / arb(X).sqrt())
    f = arb(X).rsqrt() * (-(q * LX * LX)).exp(); I = pi.sqrt() / S * (1 / (4 * S * S)).exp() * (S * LX / 2 - 1 / (2 * S)).erfc()
    T = -psi * f + th * (arb(X) * f + I); B = Bh + T
    apsi = arb('66.10526360568788')  # declared upper bound of a_psi (16-ball computation)
    print('B', B.str(12), round(time.time() - t00), flush=True)

    def eps(k, c):
        k = arb(k); x = arb(c) - k * S; return k.erfc() * ((x / 2).log() - 1 / x + apsi + 1)
    kap = 1
    while not eps(kap, H) < 2 * u * (arb(H) / (2 * pi)).log(): kap += 1

    def bracket(c):
        c = arb(c); x = c - kap * S
        return (x / (2 * pi)).log() - 1 / x - eps(kap, c) - 4 * pi.sqrt() / S * ((arb(1) / 4 - c * c) / (S * S)).exp()

    def E(t): t = arb(t); return a_ * t.log() + b_ * t.log().log() + e_
    def nu(t): t = arb(t); return ((t + 1) / (2 * pi)).log() / (2 * pi) + 2 * E(t + 1) + 1
    def G(t): t = arb(t); return 4 * pi * E(t) / (t / (2 * pi)).log()

    def R(mu, D, sig):
        mu = arb(mu); D = arb(D); tot = arb(0); j = 0
        while True:
            term = nu(H + j) * (((arb(1) / 4 + D * D - (mu + j) ** 2) / (sig * sig)).exp() + ((arb(1) / 4 + D * D - (arb(H) + j) ** 2) / (sig * sig)).exp())
            tot += term
            if j > 2 and term < arb(2) ** -120 * tot: break
            j += 1
        qq = (-(2 * (mu + j) + 1) / (sig * sig)).exp()
        return tot + term * qq * (2 - qq) / (1 - qq) ** 2

    def smallest(fn):
        lo, hi = 0.0, 1.0
        while not fn(hi): hi *= 2
        while True:
            m = (lo + hi) / 2
            if m in (lo, hi): return hi
            if fn(m): hi = m
            else: lo = m
    g1 = acb.zeta_zero(1).imag
    d1 = smallest(lambda d: R(d, g1, S) < 1)
    gg = G(arb(H) - d1)
    for _ in range(60):
        gg = G(arb(H) - d1 - gg - 1)
    G1 = arb(gg.upper()) + arb(10) ** -30          # declared: a margin of 10^-30 above the fixed point
    assert G(arb(H) - d1 - G1 - 1) <= G1
    Dm = lambda m: G1 / 2 if arb(m) >= G1 / 2 else G1
    mu = smallest(lambda m: R(m, Dm(m), S) < 1)
    Rmu = R(mu, Dm(mu), S); Rd = R(d1, g1, S)
    tr = det['slices']
    cover_lo = arb(H) - arb(mu) >= arb(tr[0]['lo'])
    Clast = tr[-1]['hi']
    crC = bracket(Clast) - 2 * B
    res.update(mu=mu, d1=d1, G1=float(G1.mid()), R_mu=str(Rmu), R_d1=str(Rd), kappa=kap, B=B.str(15), head=Bh.str(15), tail=T.str(10), C=Clast, bracket_C=str(crC), bracket_H_without_saving=str(bracket(arb(H) - arb(mu)) - 2 * B), covers_bottom=bool(cover_lo))
    print({k: res[k] for k in ('mu', 'd1', 'R_mu', 'R_d1', 'kappa', 'bracket_C', 'bracket_H_without_saving', 'covers_bottom')}, round(time.time() - t00), flush=True)
    PY = g['PY']
    slices = []; all_ok = bool(Rmu < 1) and bool(Rd < 1) and bool(crC > 0) and bool(cover_lo)
    if PROCS > 1:
        import multiprocessing as mp
        pool = mp.get_context('spawn').Pool(PROCS)
    for t in tr:
        lo, hi = t['lo'], t['hi']
        assert t is tr[-1] or hi == tr[tr.index(t) + 1]['lo']
        dball = B - bracket(lo) / 2
        sums = arb(0); rows = []; dup = float(dball.upper()); dup = math.nextafter(dup, math.inf)
        for b in t['blocks']:
            s = b['s']; sums += arb(repr(s))
            delta = arb(2) ** (-b['dk'])
            ctx.prec = 800
            jlo = g['ifloor'](arb(lo) / delta); jhi = g['iceil'](arb(hi) / delta) + 1
            ctx.prec = 200
            js = CAPT[(b['primes'][0], b['primes'][1], repr(s), jlo, jhi)]
            t1 = time.time()
            if js:
                if PROCS > 1 and len(js) > 4000:
                    k = max(1, len(js) // (PROCS * 8) + 1)
                    parts = pool.map(ball_worker, [(js[i:i + k], b['dk'], dup, repr(S_IN), PY) for i in range(0, len(js), k)])
                else:
                    parts = [ball_worker((js, b['dk'], dup, repr(S_IN), PY))]
                ctx.prec = 200
                worst = min((x[0] for x in parts), key=lambda z: z[0]); used = max(x[1] for x in parts); bad = [j for x in parts for j in x[2]]
            else:
                worst, used, bad = None, 0, []
            rows.append(dict(primes=b['primes'], n=b['n'], s=s, dk=b['dk'], nodes=b['nodes'], candidates=len(js), primes_max=used, failures=len(bad), worst_saving=worst, seconds=round(time.time() - t1)))
            print(rows[-1], flush=True)
            if bad: all_ok = False
        margin = sums - dball
        passed = bool(margin > 0); all_ok = all_ok and passed
        slices.append(dict(lo=lo, hi=hi, deficit=dball.str(12), sum_s=sums.str(12), margin=float(margin.lower()), passed=passed, blocks=rows))
        print('slice', lo, hi, dball.str(8), sums.str(8), passed, round(time.time() - t00), flush=True)
    res.update(slices=slices, certified=all_ok, seconds=round(time.time() - t00))
    name.write_text(json.dumps(res, indent=1, default=float), encoding='utf-8')
    print('CERTIFIED', all_ok, res['seconds'], flush=True)
