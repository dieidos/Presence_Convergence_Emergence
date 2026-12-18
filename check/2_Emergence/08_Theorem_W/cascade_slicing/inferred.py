"""The width S_N(X) inferred by non-alignment: no target S, no chosen C, blocks, s, delta or slices.
Inputs in letters: H, X, Trudgian's a, b, e. One new input: N, a budget of nodes. Plan only, not a certificate:
read and executed in memory by ../n4_sn.py and ../n4_sn_mu100.py, which make the proof decision in balls.
Calls cascade.exe (build: rustc -O cascade.rs) and, through ../certificate_053/cert053.py, enum_cert.exe."""
import json, math, subprocess, sys, tempfile, time
from pathlib import Path
import numpy as np
HERE = Path(__file__).parent
BASE = HERE.parent / 'certificate_053'
src = (BASE / 'cert053.py').read_text(encoding='utf-8')
exec(src.replace("HERE = Path(__file__).parent; EXE = HERE / 'enum_cert.exe'", "EXE = Path(r'" + str(BASE / 'enum_cert.exe') + "')"))
HERE = Path(__file__).parent
CASC = HERE / 'cascade.exe'
ctx.prec = 800
H_ = float(H); XB = 10 ** 8; T1 = 28.0; G1Z = 14.134725141734695   # gamma_1, the first zero
s_ = np.ones(XB + 1, bool); s_[:2] = False
for i in range(2, 10001):
    if s_[i]:
        s_[i * i::i] = False
PRX = np.flatnonzero(s_).astype(float); del s_
LGX = np.log(PRX); PSI = 0.0
LN = []; LL = []
k = 1; lg = LGX.copy()
while len(lg):
    LN.append(k * lg); LL.append(lg); PSI += float(lg.sum()); k += 1; lg = lg[np.exp(k * lg) <= XB]
LN = np.concatenate(LN); LL = np.concatenate(LL)
LX = math.log(XB); TH = math.log(4) * (1 + math.log2(XB) / math.sqrt(XB))
del PRX
PY = primes_upto(10 ** 6)                       # candidates that exhaust these are reported, not hidden
MY = [ifloor(arb(int(p)).log() / TW * 2 ** 160) for p in PY]; LY = np.log(np.array(PY, float))
print('primes', len(PY), round(time.time() - t0), flush=True)


def B_of(S):
    q = S * S / 4
    f = XB ** -.5 * math.exp(-q * LX * LX)
    I = math.sqrt(math.pi) / S * math.exp(1 / (4 * S * S)) * math.erfc(S * LX / 2 - 1 / (2 * S))
    return float(np.sum(LL * np.exp(-LN / 2 - q * LN * LN))) - PSI * f + TH * (XB * f + I)


def eps(k, S, c):
    return math.erfc(k) * (4.2287 + 3 + 2 * math.log(2 + c + k * S)) + S * math.exp(-k * k) / math.sqrt(math.pi)


def kappa(S):
    k = 1
    while not eps(k, S, H_) < 2 ** -52 * math.log(H_ / (2 * math.pi)):
        k += 1
    return k


def Phi0(S, c):
    k = kappa(S); cm = c - k * S
    return math.log(cm / (2 * math.pi)) - 2 / cm - eps(k, S, c)


def E_(T):
    return .112 * math.log(T) + .278 * math.log(math.log(T)) + 2.51


def nu(t):
    return math.log((t + 1) / (2 * math.pi)) / (2 * math.pi) + 2 * E_(t + 1) + 1


def G_(T):
    return 4 * math.pi * E_(T) / math.log(T / (2 * math.pi))


def sexp(x):
    return math.inf if x > 700 else math.exp(x)


def R1(mu, sig, D):
    tot = 0.0; j = 0
    while True:
        term = nu(H_ + j) * sexp((.25 + D * D - (mu + j) ** 2) / (sig * sig))
        if term == math.inf:
            return term
        tot += term
        if j > 2 and term < 2 ** -52 * tot:
            return tot
        j += 1


def smallest(f):
    lo, hi = 0.0, 1.0
    while not f(hi):
        hi *= 2
    while True:
        m = (lo + hi) / 2
        if m in (lo, hi):
            return hi
        lo, hi = (lo, m) if f(m) else (m, hi)


def mu_of(S):
    d1 = smallest(lambda d: R1(d, S, G1Z) < 1)
    g = G_(H_ - d1)
    while True:
        g2 = G_(H_ - d1 - g - 1)
        if g2 == g:
            break
        g = g2
    return smallest(lambda m: R1(m, S, g / 2 if m >= g / 2 else g) < 1), d1


LOG = {p: arb(int(p)).log() for p in PR[:400]}
LOG_E = {p: ifloor(LOG[p] * 2 ** E_BITS) for p in LOG}
LOG_F = {p: float(LOG[p].mid()) for p in LOG}
PI_E = ifloor(TW * 2 ** E_BITS)


def wt(S, p):
    u = LOG_F[p]; return u * p ** -.5 * math.exp(-S * S * u * u / 4)


VOL = [0.0] + [k / 2 * math.log(math.pi) - math.lgamma(k / 2 + 1) for k in range(1, 500)]


def est(S, block, s, jhi, dk):
    """log10 of the nodes by Gaussian heuristic on the reduced basis' Gram-Schmidt profile."""
    delta = 2.0 ** -dk; n = len(block); A = []; ee = 0.0
    for p in block:
        w = wt(S, p); T = math.pi if s >= 2 * w else math.acos(1 - s / w)
        v = w * (1 - math.cos(T)) / (T * T); a = math.sqrt(v); A.append(int(a * 2 ** A_BITS)); ee += (a * delta * LOG_F[p] / 2) ** 2
    R = math.sqrt(s) + math.sqrt(ee)
    Kint = int(R / math.sqrt(n) / (jhi + 1) * SC) + 1
    rows = [[0] * (n + 1) for _ in range(n + 1)]
    rows[0][0] = Kint
    for i, p in enumerate(block):
        rows[0][i + 1] = A[i] * (LOG_E[p] >> dk); rows[i + 1][i + 1] = A[i] * PI_E
    Bm = fmpz_mat(rows).lll()
    M = np.array([[float(int(Bm[i, j]) >> 40) / 2.0 ** (E_BITS + A_BITS - 40) for j in range(n + 1)] for i in range(n + 1)])
    r = np.abs(np.diag(np.linalg.qr(M.T)[1]))
    R2 = R * R * (1 + 1 / n); lr = .5 * math.log(R2); tot = -math.inf; acc = 0.0
    for k in range(1, n + 2):
        acc += math.log(r[n + 1 - k])
        tot = np.logaddexp(tot, VOL[k] + k * lr - acc)
    return tot / math.log(10), (dk,)


def best_for(S, block, N, jhi_of):
    """Largest s whose estimate stays under N, with the best dyadic delta."""
    G0 = sum(wt(S, p) for p in block); best = (0.0, None); lN = math.log10(N)
    for dk in (4, 5, 6, 7, 8):
        lo, hi = 0.0, G0
        jh = jhi_of(dk)
        for _ in range(9):
            m = (lo + hi) / 2
            lo, hi = (m, hi) if est(S, block, m, jh, dk)[0] <= lN else (lo, m)
        if lo > best[0]:
            best = (lo, dk)
        elif best[1] is not None and lo < best[0]:
            break
    return best


def plan(S, lo, hi, d, N):
    idx = 0; out = []; total = 0.0
    while total <= d and idx + 8 < len(PR[:400]):
        pick = (0.0, None, None); stall = 0
        for n in (8, 11, 16, 23, 32, 45, 64, 90):
            if idx + n > 400:
                break
            bl = PR[idx:idx + n]
            s, dk = best_for(S, bl, N, lambda k: int(hi * 2 ** k) + 2)
            if s > pick[0]:
                pick = (s, dk, n); stall = 0
            else:
                stall += 1
                if stall == 2:
                    break
        if pick[1] is None or pick[0] < (d - total) / 64:
            break
        out.append(dict(idx=idx, n=pick[2], s=pick[0], dk=pick[1])); total += pick[0]; idx += pick[2]
    return out, total


def cascade(js, S, dk, d):
    with tempfile.TemporaryDirectory() as td:
        f = Path(td) / 'c.txt'
        W = LY * np.array(PY, float) ** -.5 * np.exp(-S * S * LY * LY / 4)
        lines = [f'{len(PY)} {2.0 ** -dk!r} {d!r}']
        mask = 2 ** 128 - 1
        for i in range(len(PY)):
            lines.append(f'{float(W[i])!r} {(MY[i] >> (32 + dk)) & mask} {float(LY[i])!r}')
        lines.append(' '.join(str(j) for j in js))
        f.write_text('\n'.join(lines))
        r = dict(kv.split('=') for kv in subprocess.run([str(CASC), str(f)], capture_output=True, text=True, check=True).stdout.split())
    return dict(n=int(r['n']), bad=int(r['bad']), worst=float(r['worst']), j=int(r['j']), used=int(r['used']))


def close_slice(S, lo, hi, d, N, budget):
    """Run the plan on [lo, hi]. Returns (closed, nodes, detail)."""
    global DELTA
    p, tot = plan(S, lo, hi, d, N)
    if tot <= d:
        return False, 0, dict(reason='estimate', total=tot, plan=p)
    Sa = arb(repr(S)); nodes = 0; got = 0.0; rows = []
    for b in p:
        bl = PR[b['idx']:b['idx'] + b['n']]; DELTA = arb(2) ** (-b['dk']); s = b['s']
        jlo = ifloor(arb(lo) / DELTA); jhi = iceil(arb(hi) / DELTA) + 1
        for _ in range(12):
            r = enumerate_block(bl, repr(s), jlo, jhi, S_=Sa, budget=2 * N)
            nodes += r['nodes']
            if r['complete'] or nodes > budget:
                break
            s *= .9
        if not r['complete']:
            return False, nodes, dict(reason='enumeration', block=b, nodes=r['nodes'])
        c = cascade(r['js'], S, b['dk'], d) if r['js'] else None
        if c and c['bad']:
            return False, nodes, dict(reason='candidate', block=b, cascade=c)
        got += s; rows.append(dict(primes=[bl[0], bl[-1]], n=b['n'], s=s, dk=b['dk'], nodes=r['nodes'], est=est(S, bl, s, int(hi * 2 ** b['dk']) + 2, b['dk'])[0], candidates=len(r['js']), cascade=c))
    if got <= d:
        return False, nodes, dict(reason='saving', total=got, blocks=rows)
    return True, nodes, dict(total=got, blocks=rows)


def closes(S, N):
    B = B_of(S); mu, d1 = mu_of(S); lo = H_ - mu
    d0 = B - Phi0(S, lo) / 2
    if d0 <= 0:
        return True, dict(S=S, B=B, mu=mu, d1=d1, deficit=d0, slices=[], nodes=0)
    C = math.exp(2 * B) * 2 * math.pi
    for _ in range(60):
        C = 2 * math.pi * math.exp(2 * B + 2 / C + eps(kappa(S), S, C)) + kappa(S) * S
    C *= 1 + 2 ** -40
    budget = N * max(1, math.ceil(math.log2(C / lo))); used = 0; sl = []
    if plan(S, lo, lo * math.exp(2 ** -12), d0, N)[1] <= d0:   # the shortest slice cannot close: no need to halve down to it
        print(f'S={S} N={N:.0e} shortest slice closed at the estimate: no, d={d0:.3f} {round(time.time() - t0)}', flush=True)
        return False, dict(S=S, B=B, mu=mu, d1=d1, C=C, deficit=d0, stop='shortest slice', slices=[], nodes=0, budget=budget)
    while lo < C:
        d = B - Phi0(S, lo) / 2; hi = C
        if d <= 0:
            break
        while True:
            ok, n, det = close_slice(S, lo, hi, d, N, budget - used); used += n
            print(f'S={S} N={N:.0e} [{lo:.4e},{hi:.4e}] d={d:.3f} ok={ok} nodes={n} {det.get("reason", "")} {round(time.time() - t0)}', flush=True)
            if ok:
                sl.append(dict(lo=lo, hi=hi, deficit=d, nodes=n, **det)); break
            if used > budget or math.log(hi / lo) < 2 ** -12:
                return False, dict(S=S, B=B, mu=mu, d1=d1, C=C, deficit=d0, stop=dict(lo=lo, hi=hi, d=d, **det), slices=sl, nodes=used, budget=budget)
            hi = math.exp((math.log(lo) + math.log(hi)) / 2)
        lo = hi
    return True, dict(S=S, B=B, mu=mu, d1=d1, C=C, deficit=d0, slices=sl, nodes=used, budget=budget)
