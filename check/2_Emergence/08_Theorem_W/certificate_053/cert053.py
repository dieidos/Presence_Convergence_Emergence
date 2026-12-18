"""Lattice enumeration for the certificate Lambda_R <= 0.53: constants, primes, weights and enumerate_block,
which calls enum_cert.exe (build: rustc -O enum_cert.rs). Read and executed in memory by ../cascade_slicing/inferred.py."""
import json, math, subprocess, sys, tempfile, time
sys.stdout.reconfigure(encoding='utf-8')
from pathlib import Path
import numpy as np
from flint import arb, acb, fmpz_mat, ctx
ctx.prec = 800
HERE = Path(__file__).parent; EXE = HERE / 'enum_cert.exe'
H = 3000175332800; X = 10 ** 8; KAPPA = 6
S = arb('0.53'); MU = arb('1.876110'); D1 = arb('14.17350')
DELTA = arb('0.02'); C = 13 * 10 ** 12
E_BITS = 100; A_BITS = 50; SC = 2 ** (E_BITS + A_BITS)
a_, b_, e_ = arb('0.112'), arb('0.278'), arb('2.51')
PI = arb.pi(); TW = 2 * PI
t0 = time.time()


def primes_upto(N):
    s = np.ones(N + 1, bool); s[:2] = False
    for i in range(2, math.isqrt(N) + 1):
        if s[i]:
            s[i * i::i] = False
    return np.flatnonzero(s).tolist()


PR = primes_upto(10 ** 4)


def weight(p, S_=S):
    u = arb(p).log()
    return u * arb(p).rsqrt() * (-(S_ * S_ * u * u / 4)).exp()


def ifloor(x):
    return int(x.lower().floor().unique_fmpz())


def iceil(x):
    return int(x.upper().ceil().unique_fmpz())


def fl_up(x):
    return math.nextafter(float(x.upper()), math.inf) * (1 + 1e-15)


def fl_lo(x):
    return math.nextafter(float(x.lower()), -math.inf) * (1 - 1e-15)


def enumerate_block(block, s, jlo, jhi, S_=S, budget=10 ** 9):
    """Return listed j, nodes, block weight and the data needed to bound the cells."""
    s = arb(s); n = len(block); N = n + 1
    W = [weight(p, S_) for p in block]; L = [arb(p).log() for p in block]
    A = []
    for w in W:
        if s >= 2 * w:
            T = PI
        else:
            assert s < 2 * w
            T = (1 - s / w).acos()
        v = w * (1 - T.cos()) / (T * T)
        assert v > 0
        A.append(ifloor(v.sqrt() * 2 ** A_BITS))
    a = [arb(x) / 2 ** A_BITS for x in A]
    e = sum(((ai * DELTA * li / 2) ** 2 for ai, li in zip(a, L)), arb(0)).sqrt()
    jmax = jhi + 1
    kmax = iceil(arb(jmax) * DELTA * L[-1] / TW) + 2
    trunc = sum((ai * ai for ai in a), arb(0)).sqrt() * (jmax + kmax) * arb(2) ** (-E_BITS + 1)
    R = s.sqrt() + e + trunc
    tau = (arb(1) / n).sqrt()
    kappa = tau * R / jmax
    Kint = ifloor(kappa * SC) + 1
    R2 = R * R + (arb(Kint) / SC * jmax) ** 2
    D = [ifloor(DELTA * li * 2 ** E_BITS) for li in L]
    P = ifloor(TW * 2 ** E_BITS)
    rows = [[0] * N for _ in range(N)]
    rows[0][0] = Kint
    for i in range(n):
        rows[0][i + 1] = A[i] * D[i]
        rows[i + 1][i + 1] = A[i] * P
    Bm = fmpz_mat(rows).lll()
    B = [[int(Bm[i, j]) for j in range(N)] for i in range(N)]
    jc = []
    for r in B:
        assert r[0] % Kint == 0
        jc.append(r[0] // Kint)
    assert abs(int(fmpz_mat(B).det())) == abs(int(fmpz_mat(rows).det()))   # same lattice
    Barb = [[arb(x) / SC for x in r] for r in B]
    bs = [list(r) for r in Barb]; nrm = [arb(0)] * N
    mu = [[arb(0)] * N for _ in range(N)]
    for i in range(N):
        for j in range(i):
            mu[i][j] = sum((Barb[i][k] * bs[j][k] for k in range(N)), arb(0)) / nrm[j]
            bs[i] = [bs[i][k] - mu[i][j] * bs[j][k] for k in range(N)]
        nrm[i] = sum((x * x for x in bs[i]), arb(0))
        assert nrm[i] > 0
    with tempfile.TemporaryDirectory() as td:
        inp = Path(td) / 'in.txt'; out = Path(td) / 'out.txt'
        lines = [f'{N} {fl_up(R2)!r} {budget} {jlo} {jhi}', ' '.join(repr(fl_lo(x)) for x in nrm), ' '.join(str(j) for j in jc)]
        for i in range(N):
            lines.append(' '.join(repr(float(mu[i][j].mid())) for j in range(i)))
        inp.write_text('\n'.join(lines))
        res = subprocess.run([str(EXE), str(inp), str(out)], capture_output=True, text=True, check=True).stdout
        r = dict(kv.split('=') for kv in res.split())
        js = [int(x) for x in out.read_text().split()]
    return dict(js=js, complete=r['complete'] == 'true', nodes=int(r['nodes']), leaves=int(r['leaves']), W=W, L=L, R=R, R2=R2, s=s)


def upper_on_cell(j, W, L):
    c0 = arb(j) * DELTA
    g = arb(0); d = arb(0); m2 = arb(0)
    for w, l in zip(W, L):
        x = c0 * l
        g += w * x.cos(); d += w * l * x.sin(); m2 += w * l * l
    return g + abs(d) * DELTA / 2 + m2 * DELTA * DELTA / 8
