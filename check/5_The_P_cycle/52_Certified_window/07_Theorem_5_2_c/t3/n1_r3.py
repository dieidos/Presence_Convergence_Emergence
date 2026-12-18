"""Overnight, point 1. Windows by the margin, in the sense of the statement: extension by Cholesky in balls, no float in the decision.
python n1_r3.py S X [modes]   (writes n1_<S>_<X>.json)
At fixed S, X, all the entries in balls are computed once; then, for each mode, d(S) by bisection with step 2^-4.
Modes:
 a = statement of no. 3: Cholesky of W; a window keeps its first arch; succeeds if Cholesky passes there and if mu_c > 0.
 b = closure with reserve: Cholesky of W - rho(d) I, where rho(d) bounds the row sum of the cross blocks at gap d; same condition on the first arch.
 c = as b, and the window starts at the first arch at distance >= d where Cholesky passes alone (arches skipped one by one). Used to read the floor of X.
Bound of the blocks: ||C|| <= max row sum of |entry|, entries bounded without zeros (kabs_bound).
Declared numbers: T = 800; step 2^-4 of d; band cut 2^-60."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import sys, json, time, pickle
from b_lib import *

S = float(sys.argv[1]); X = int(float(sys.argv[2])); T = 800
t0 = time.time()
MIDS = gram_mids(T).tolist(); N_ = len(MIDS)
Sa = arb(S)
ctx.prec = 96
B = Ball(S, X)
print('init', round(time.time() - t0), B.TAIL.str(6), flush=True)
AM = np.array(MIDS)
# bounds of |entry| for all pairs, without zeros, in floats rounded up
Eabs = np.zeros((N_, N_))
for i in range(N_):
    for j in range(i + 1, N_):
        a, b = arb(MIDS[i]), arb(MIDS[j])
        e = 2 * (-(a - b) ** 2 / (4 * Sa * Sa)).exp() * kabs_bound((a + b) / 2, S) + 2 * (-(a + b) ** 2 / (4 * Sa * Sa)).exp() * kabs_bound((a - b) / 2, S)
        Eabs[i, j] = Eabs[j, i] = math.nextafter(float(e.upper()), math.inf)
print('bounds', round(time.time() - t0), flush=True)
ENT = {}


def entry(i, j):
    if i > j: i, j = j, i
    v = ENT.get((i, j))
    if v is None:
        a, b = MIDS[i], MIDS[j]
        A1 = (-(arb(a) - arb(b)) ** 2 / (4 * Sa * Sa)).exp(); A2 = (-(arb(a) + arb(b)) ** 2 / (4 * Sa * Sa)).exp()
        K2 = 2 * A2 * kabs_bound((arb(a) - arb(b)) / 2, S)
        if A1 < arb(2) ** -60:
            v = arb(0, Eabs[i, j])
        else:
            v = 2 * A1 * B.k(a, b) + arb(0, math.nextafter(float(K2.upper()), math.inf))
        ENT[(i, j)] = v
    return v


class IC:
    """Incremental Cholesky in balls of W - rho*I."""

    def __init__(self, rho): self.rho = arb(rho); self.L = []; self.idx = []

    def add(self, i):
        k = len(self.idx); row = []
        for j in range(k + 1):
            jj = self.idx[j] if j < k else i
            s = entry(i, jj) - (self.rho if j == k else arb(0))
            Lj = self.L[j] if j < k else row
            for t in range(j): s -= row[t] * Lj[t]
            if j == k:
                if not s > 0: return False
                row.append(s.sqrt())
            else:
                row.append(s / self.L[j][j])
        self.L.append(row); self.idx.append(i)
        return True


def rho_of(d):
    M = Eabs.copy(); M[np.abs(np.subtract.outer(AM, AM)) < d] = 0.0
    return float(M.sum(1).max()) * (1 + 2.0 ** -30)


def build(d, mode):
    rho = rho_of(d) if mode in 'bc' else 0.0
    wins = []; i = 0; ok = True
    while i < N_:
        ch = IC(rho)
        if not ch.add(i):
            if mode == 'c':
                i += 1; continue
            return None, rho
        j = i + 1
        while j < N_ and ch.add(j): j += 1
        wins.append(list(range(i, j)))
        last = MIDS[j - 1]
        while j < N_ and MIDS[j] - last < d: j += 1
        i = j
    return (wins or None), rho


def certify(wins):
    """mu_w by bisection on Cholesky (resolution radius/64, proved lower bound), cross blocks by row sum."""
    ret = sorted(i for w in wins for i in w)
    out = []; mus = []
    for w in wins:
        M = [[entry(i, j) for j in w] for i in w]
        mu, l, rad = mu_proved(M)
        rows = np.setdiff1d(ret, w)
        cr = float(Eabs[np.ix_(w, rows)].sum(1).max()) if len(rows) else 0.0
        out.append(dict(start=MIDS[w[0]], end=MIDS[w[-1]], wheels=len(w), mu=mu, cross=cr, lam=l, radius=rad))
    mu_c = min(o['mu'] - o['cross'] for o in out)
    return mu_c, out


def quick(wins):
    """mu_c > 0 without bisection: Cholesky in balls of W - (cross of w) I on each window."""
    ret = sorted(i for w in wins for i in w)
    for w in wins:
        rows = np.setdiff1d(ret, w)
        cr = float(Eabs[np.ix_(w, rows)].sum(1).max()) if len(rows) else 0.0
        ch = IC(math.nextafter(cr, math.inf))
        for i in w:
            if not ch.add(i): return False
    return True


GRID = [k / 16 for k in range(1, 64 * 16 + 1)]     # step 2^-4, up to 64: declared bounds


def infer(mode):
    """d(S): smallest point of the 2^-4 grid where the construction succeeds, by increasing sweep (success is not monotone in d)."""
    # fields of the result: 'first_arch' = failures at the first arch, 'cross_blocks' = failures from the cross blocks, 'one_wheel' = one-wheel windows
    fails = dict(first_arch=0, cross_blocks=0)
    for d in GRID:
        wins, rho = build(d, mode)
        if wins is None:
            fails['first_arch'] += 1; continue
        if not quick(wins):
            fails['cross_blocks'] += 1; continue
        mu_c, out = certify(wins)
        if mu_c <= 0:
            fails['cross_blocks'] += 1; continue
        return dict(mode=mode, succeeds=True, d=d, windows=len(wins), wheels=sum(map(len, wins)), mu_c=mu_c, one_wheel=sum(len(w) == 1 for w in wins), longest=max(map(len, wins)), rho=rho, failures_before=fails, detail=out)
    return dict(mode=mode, succeeds=False, failures=fails)


def infer_c():
    """Reading of the floor due to X: the arch that fails alone is skipped. No smallest d (it degenerates): maximal coverage over d = 2, 2.5, ..., 16."""
    best = None; tab = []
    for d in [k / 2 for k in range(4, 33)]:
        wins, rho = build(d, 'c')
        if wins is None or not quick(wins): tab.append((d, None)); continue
        r = sum(map(len, wins)); tab.append((d, r))
        if best is None or r > best[0]: best = (r, d, wins)
    if best is None: return dict(mode='c', succeeds=False, table=tab)
    mu_c, out = certify(best[2])
    return dict(mode='c', succeeds=bool(mu_c > 0), d=best[1], windows=len(best[2]), wheels=best[0], mu_c=mu_c, one_wheel=sum(len(w) == 1 for w in best[2]), longest=max(map(len, best[2])), table=tab)


# to read the floor due to X: arches that pass alone
res = dict(S=S, X=X, TAIL=B.TAIL.str(10))
alone = 0
for i in range(N_):
    alone += bool(entry(i, i) > 0)
res['arches_positive_alone'] = alone
for mode in sys.argv[3] if len(sys.argv) > 3 else 'abc':
    res[mode] = infer_c() if mode == 'c' else infer(mode)
    print(mode, {k: v for k, v in res[mode].items() if k not in ('detail', 'table')}, round(time.time() - t0), flush=True)
    json.dump(res, open(os.path.join(HERE, f'n1_{S}_{X}.json'), 'w'), indent=1)
res['seconds'] = round(time.time() - t0)
json.dump(res, open(os.path.join(HERE, f'n1_{S}_{X}.json'), 'w'), indent=1)
print('done', res['seconds'], flush=True)
