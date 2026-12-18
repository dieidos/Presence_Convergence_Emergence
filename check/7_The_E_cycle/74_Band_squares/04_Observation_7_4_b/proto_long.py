"""Prototype (exact integers) of the band Gram certificate on a long stretch (export_long_T*_N*.json).
Data: band entries |i - j| < NEAR in balls; beyond, only a bound of each row sum (farrow).
Certificate: uniform shift sigma, C carried by the band i - k < 3 (from the Cholesky of the band of
M - sigma I, in double-double via mpmath on the band only), residual computed exactly on |i - j| < NEAR.
Check, row by row: sigma - sum_{|i-j|<NEAR} (R_ij + |E_ij|) - far_i >= mu.
Usage: python proto_long.py export_long_T1000_N360.json [B]   (B = 3 by default; B <= NEAR)"""
import os, sys, json
from fractions import Fraction as Fr
import mpmath as mp

HERE = os.path.dirname(os.path.abspath(__file__))
P, Q = 64, 48
B = int(sys.argv[2]) if len(sys.argv) > 2 else 3     # width of the band of the factor: blocks on B consecutive wheels


def fr(me):
    return Fr(me[0]) * Fr(2) ** me[1]


def fl(x):  # floor(x 2^P)
    v = x * (1 << P); return v.numerator // v.denominator


def ce(x):
    v = x * (1 << P); return -((-v.numerator) // v.denominator)


def main():
    d = json.load(open(os.path.join(HERE, sys.argv[1])))
    n, K = d['N'], d['NEAR']
    Mb = [[fl(fr(d['band'][i][e][0])) if d['band'][i][e] else 0 for e in range(K)] for i in range(n)]
    Rb = [[ce(fr(d['band'][i][e][1])) + 1 if d['band'][i][e] else 0 for e in range(K)] for i in range(n)]
    far = [ce(fr(x)) + 1 for x in d['farrow']]
    def Mf(i, j):
        if i > j: i, j = j, i
        return Mb[i][j - i] if j - i < K else 0
    def Rf(i, j):
        if i > j: i, j = j, i
        return Rb[i][j - i] if j - i < K else 0
    # off-band (|i-j| >= B) part of the band data, and radii: row sums
    rowR = [sum(Rf(i, j) for j in range(max(0, i - K + 1), min(n, i + K))) + far[i] for i in range(n)]
    off = [sum(abs(Mf(i, j)) for j in range(max(0, i - K + 1), min(n, i + K)) if abs(i - j) >= B) for i in range(n)]
    # lambda_min of the band-B truncation, by bisection on the LDL^T pivots (exact enough in mpmath)
    mp.mp.prec = P + 64
    def pivots_ok(t):
        piv = []; L = {}
        for i in range(n):
            for j in range(max(0, i - B + 1), i + 1):
                s = mp.mpf(Mf(i, j)) / mp.mpf(2) ** P - (t if i == j else 0)
                for k in range(max(0, i - B + 1), j):
                    s -= L[(i, k)] * L[(j, k)] * piv[k]
                if i == j:
                    if s <= 0: return None
                    piv.append(s); L[(i, i)] = mp.mpf(1)
                else:
                    L[(i, j)] = s / piv[j]
        return L, piv
    lo, hi = mp.mpf(0), mp.mpf(1)
    for _ in range(50):
        mid = (lo + hi) / 2
        if pivots_ok(mid) is not None: lo = mid
        else: hi = mid
    lamB = lo
    tgt = lamB - mp.mpf(max(rowR[i] + off[i] for i in range(n))) / mp.mpf(2) ** P
    print('lamB', float(lamB), 'max rowR', max(rowR) / 2 ** P, 'max off', max(off) / 2 ** P, flush=True)
    assert tgt > 0
    sig = max(rowR[i] + off[i] for i in range(n)) + int(mp.floor(tgt * mp.mpf(98) / 100 * mp.mpf(2) ** P))
    L, piv = pivots_ok(mp.mpf(sig) / mp.mpf(2) ** P)
    # C = sqrt(D) L^T: C[k][i] = L[i][k] sqrt(piv[k]), column i has entries k in [i-B+1, i]
    col = [[int(mp.nint(L[(i, k)] * mp.sqrt(piv[k]) * mp.mpf(2) ** Q)) for k in range(max(0, i - B + 1), i + 1)] for i in range(n)]
    def C(k, i):
        lo_ = max(0, i - B + 1)
        return col[i][k - lo_] if lo_ <= k <= i else 0
    mu = None
    for i in range(n):
        tot = far[i] * 4 ** Q
        for j in range(max(0, i - K + 1), min(n, i + K)):
            g = sum(C(k, i) * C(k, j) for k in range(max(0, i - B + 1, j - B + 1), min(i, j) + 1))
            e = (Mf(i, j) - (sig if i == j else 0)) * 4 ** Q - 2 ** P * g
            tot += Rf(i, j) * 4 ** Q + abs(e)
        m = sig * 4 ** Q - tot
        mu = m if mu is None else min(mu, m)
    mu //= 4 ** Q
    print('T', d['T'], 'n', n, 'mu', float(Fr(mu, 1 << P)), 'ok', mu > 0)
    json.dump(dict(T=d['T'], n=n, K=K, B=B, P=P, Q=Q, sigma=sig, mu=mu, Mb=Mb, Rb=Rb, far=far, col=col),
              open(os.path.join(HERE, os.path.basename(sys.argv[1]).replace('export_long_', 'cert_long_')), 'w'))


if __name__ == '__main__':
    main()
