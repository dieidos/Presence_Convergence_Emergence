"""n4_sn.py reduced to one slice: [H − 100, LO1], LO1 = lo of slice 1 of the deposited certificate
n4_0.51953125_1000000000.json. Same plan (inferred.close_slice), same enumeration
(certificate_053/enum_cert.exe), same decision in balls (ball_worker unchanged). Build the two executables first (see n4_sn.py).
The merged output is n4_0.51953125_1000000000_mu100.json.
Usage: python n4_sn_mu100.py S N [procs]"""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import sys, os, json, math, time
sys.dont_write_bytecode = True
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from pathlib import Path
THIS = Path(os.path.abspath(sys.argv[0])).parent
ROOTR = THIS   # 08_Theorem_W/, which holds cascade_slicing/ and certificate_053/
ORIG = THIS / 'n4_0.51953125_1000000000.json'
S_IN = float(sys.argv[1]); N_IN = int(float(sys.argv[2])); PROCS = int(sys.argv[3]) if len(sys.argv) > 3 else 1
MU_LEAN = 100


def ball_worker(args):
    """Unchanged (n4_sn.py)."""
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
    orig = json.loads(ORIG.read_text(encoding='utf-8'))
    assert orig['S'] == S_IN and orig['N'] == N_IN and orig['certified'] is True
    INF = ROOTR / 'cascade_slicing' / 'inferred.py'
    src = INF.read_text(encoding='utf-8')
    argv0 = sys.argv
    sys.argv = ['inferred']
    g = {'__name__': 'inf', '__file__': str(INF)}
    exec(compile(src, 'inferred', 'exec'), g)
    sys.argv = argv0
    arb = g['arb']; acb = g['acb']; ctx = g['ctx']; np = g['np']
    CAPT = {}
    eb0 = g['enumerate_block']

    def eb(block, s, jlo, jhi, S_=None, budget=10 ** 9):
        r = eb0(block, s, jlo, jhi, S_=S_, budget=budget)
        CAPT[(block[0], block[-1], s, jlo, jhi)] = r['js']
        return r
    g['enumerate_block'] = eb
    H = 3000175332800
    LO = float(H - MU_LEAN)                      # 3000175332700.0, exact in double
    HI = orig['slices'][0]['lo']               # 3000175332798.139: contiguous with slice 1
    assert LO < HI
    d = g['B_of'](S_IN) - g['Phi0'](S_IN, LO) / 2
    budget = N_IN * 5                            # same budget as the original plan (N·⌈log₂(C/lo)⌉ = 5N)
    ok, nodes, det = g['close_slice'](S_IN, LO, HI, d, N_IN, budget)
    print('plan', ok, nodes, {k: det.get(k) for k in ('reason', 'total')}, round(time.time() - t00), flush=True)
    res = dict(S=S_IN, N=N_IN, mu_lean=MU_LEAN, plan_closed=ok, plan=dict(lo=LO, hi=HI, deficit=d, nodes=nodes, budget=budget))
    name = THIS / f'n4_slice0_{S_IN}_{N_IN}.json'
    if not ok:
        res['stop'] = str(det)[:2000]; res['certified'] = False
        name.write_text(json.dumps(res, indent=1, default=float), encoding='utf-8'); print('not closed', flush=True); sys.exit()
    tr = [dict(lo=LO, hi=HI, deficit=d, nodes=nodes, **det)]
    # ---- balls (unchanged, except μ and d₁: at μ = d₁ = 100, R < 1 is proved in Lean, R_lt_one)
    from b_lib import prime_powers
    ctx.prec = 200
    X = 10 ** 8; S = arb(repr(S_IN)); pi = arb.pi(); u = arb(2) ** -53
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
    apsi = arb('66.10526360568788')
    print('B', B.str(12), round(time.time() - t00), flush=True)

    def eps(k, c):
        k = arb(k); x = arb(c) - k * S; return k.erfc() * ((x / 2).log() - 1 / x + apsi + 1)
    kap = 1
    while not eps(kap, H) < 2 * u * (arb(H) / (2 * pi)).log(): kap += 1

    def bracket(c):
        c = arb(c); x = c - kap * S
        return (x / (2 * pi)).log() - 1 / x - eps(kap, c) - 4 * pi.sqrt() / S * ((arb(1) / 4 - c * c) / (S * S)).exp()

    Clast = orig['slices'][-1]['hi']
    crC = bracket(Clast) - 2 * B
    cover_lo = bool(arb(H) - MU_LEAN >= arb(LO))
    contiguous = bool(arb(HI) == arb(orig['slices'][0]['lo']))
    res.update(kappa=kap, B=B.str(15), head=Bh.str(15), tail=T.str(10), C=Clast, bracket_C=str(crC),
               bracket_H100_without_saving=str(bracket(arb(H) - MU_LEAN) - 2 * B), covers_bottom=cover_lo, contiguous=contiguous)
    print({k: res[k] for k in ('kappa', 'B', 'bracket_C', 'bracket_H100_without_saving', 'covers_bottom', 'contiguous')}, round(time.time() - t00), flush=True)
    assert B.str(15) == orig['B'] and kap == orig['kappa'] and Clast == orig['C']
    PY = g['PY']
    slices = []; all_ok = bool(crC > 0) and cover_lo and contiguous and kap <= 10
    if PROCS > 1:
        import multiprocessing as mp
        pool = mp.get_context('spawn').Pool(PROCS)
    for t in tr:
        lo, hi = t['lo'], t['hi']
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
    # ---- merge: three contiguous slices from H − 100 to C, in the format of the original
    if all_ok:
        m = dict(orig)
        m['slices'] = slices + orig['slices']
        for a, b in zip(m['slices'], m['slices'][1:]):
            assert a['hi'] == b['lo']
        assert m['slices'][0]['lo'] == H - MU_LEAN and m['slices'][-1]['hi'] == m['C']
        m.update(mu_lean=MU_LEAN, covers_bottom=cover_lo, bracket_H100_without_saving=res['bracket_H100_without_saving'],
                 certified=all(t['passed'] for t in m['slices']) and orig['certified'] and all_ok,
                 seconds=orig['seconds'] + res['seconds'],
                 note='slice 0 [H-100, lo1] added by n4_sn_mu100.py; slices 1 and 2 and the fields mu, d1, R_* from the original (mu* = 1.86); at mu = d1 = 100, R < 1 is proved in Lean (R_lt_one)')
        (THIS / f'n4_{S_IN}_{N_IN}_mu100.json').write_text(json.dumps(m, indent=1, default=float), encoding='utf-8')
    print('CERTIFIED', all_ok, res['seconds'], flush=True)
