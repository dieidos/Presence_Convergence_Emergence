"""The verdict of the request at its own step, from the definitions of proof/ (verdictC of A10_06_ClosedVerdict.lean).

    python verdict_at_step.py [STEP ...]          (default: 35 36 37 38)

The request: width S = 2, centres 14 and 21, coefficients +1 and -1. At step m, with N = m + 8, the gate is
kappa_N = S^2 log N / 2 - 1/2 > 0; the verdict compares the centre A = QCalc(S, cs, a, N + 1, m, S(m+1), (m+1)^5)
with the radius B = closedQRadius(S, cs, a, N, m, S(m+1), (m+1)^5): Positive if A > B, Negative if A < -B,
Undecided if -B <= A <= B.

A is computed in ball arithmetic. QCalc is the sum over the pairs of centres of a_c a_c' e^{-(c-c')^2/4S^2}
truncCalc(S, (c+c')/2, ...). truncCalc is the pole term, the archimedean sum, -S/(2 sqrt pi) log pi and
-S/sqrt pi times the sum of Lambda(p) p^{-1/2} e^{-S^2 log^2 p / 4} cos(c log p) over 2 <= p <= N. The archimedean sum
archApprox = (1/2pi) sum_{k<n} (2R/n) fM(c - R + 2Rk/n) has n = (m+1)^5 points; it is enclosed by blocks of consecutive
points (verdict_sums.md, "How the computation reaches large steps"): on a block that does not contain c, the
Gaussian factor is monotone in |r - c|, and phi_m is even and increasing in |r|, so the bounds of each factor are
reached at the ends of the block (or at r = 0); the enclosure of the block is the exact number of its points times
the product of the two ranges. B is the closed radius of verify.py (scheduled_radius, the radius of witness_73).

Prints, for each step, the two balls and the verdict; exit code 1 if an enclosure does not decide.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import json

from flint import acb, arb, ctx, fmpq

from verify import scheduled_radius

S = 2
PAIRS = [(14, 14, 1), (21, 21, 1), (14, 21, -1), (21, 14, -1)]          # (c, c', a_c a_c')


def lam(p):
    """Lambda(p) for p >= 2 (log of the prime when p is a prime power, else 0)."""
    for q in range(2, p + 1):
        if p % q == 0:
            r = p
            while r % q == 0:
                r //= q
            return arb(q).log() if r == 1 else arb(0)


def phi(m, r):
    """phi_m(r) = log(m+1) - sum_{j<=m} (j+1/4)/((j+1/4)^2+(r/2)^2), for an exact ball r."""
    r2 = (r / 2) ** 2
    total = arb(0)
    for j in range(m + 1):
        u = arb(fmpq(4 * j + 1, 4))
        total += u / (u * u + r2)
    return arb(m + 1).log() - total


def gauss(c, r):
    return (-((r - c) / S) ** 2).exp()


def arch_sum(c, m, fine):
    """archApprox(S, c, m, R, n) by blocks of consecutive grid points."""
    R, n = S * (m + 1), (m + 1) ** 5
    step = fmpq(2 * R, n)
    c = fmpq(c.numerator, c.denominator) if isinstance(c, fmpq) else fmpq(c)
    r_at = lambda k: arb(c - R + k * step)                 # the grid point k, exact
    middle = -(-n // 2)                                    # first k with r_k >= c
    total = arb(0)
    phi0 = phi(m, arb(0))

    def block(k0, k1):                                     # points k0..k1-1, all on one side of c
        ra, rb = r_at(k0), r_at(k1 - 1)
        g = gauss(arb(c), ra).union(gauss(arb(c), rb))
        if (ra >= 0 and rb >= 0) or (ra <= 0 and rb <= 0):
            f = phi(m, ra).union(phi(m, rb))
        else:                                              # the block contains r = 0: phi_m between phi_m(0) and its ends
            f = phi0.union(phi(m, ra)).union(phi(m, rb))
        return (k1 - k0) * g * f

    def side(ks):                                          # ks: list of block boundaries, moving away from c
        nonlocal total
        for k0, k1 in zip(ks, ks[1:]):
            total += block(min(k0, k1), max(k0, k1))

    def bounds(start, stop, direction):
        """Block boundaries from start (next to c) to stop, of length `fine` in r near c, longer far away."""
        ks, k = [start], start
        while k != stop:
            d = abs(float(c - R + k * step) - float(c))
            length = fine if d < 12 else (0.25 if d < 20 else 10 ** 9)
            K = max(1, int(length / float(step)))
            k = min(stop, k + K) if direction > 0 else max(stop, k - K)
            ks.append(k)
        return ks

    side(bounds(middle, n, +1))                             # r >= c: k = middle .. n-1
    side([b + 1 for b in bounds(middle - 1, -1, -1)])       # r < c: k = 0 .. middle-1, boundaries shifted to half-open
    return total * arb(2 * R) / n / (2 * arb.pi())


def centre(m):
    cache, total = {}, arb(0)
    for c1, c2, w in PAIRS:
        mid = fmpq(c1 + c2, 2)
        if mid not in cache:
            cache[mid] = trunc_calc(mid, m)
        total += w * (-arb((c1 - c2) ** 2) / (4 * S ** 2)).exp() * cache[mid]
    return total


def trunc_calc(mid, m):
    """truncCalc(S, mid, N + 1, m, S(m+1), (m+1)^5) at the exact rational centre mid (primes p <= N = m + 8)."""
    N = m + 8
    c = arb(mid)
    pole = 2 * (-((acb(0, arb(1) / 2) - c) / S) ** 2).exp().real
    primes = sum((lam(p) / arb(p).sqrt() * (-(S ** 2) * arb(p).log() ** 2 / 4).exp() * (c * arb(p).log()).cos()
                  for p in range(2, N + 1)), arb(0))
    return (pole + arch_sum(mid, m, FINE) - S / (2 * arb.pi().sqrt()) * arb.pi().log()
            - S / arb.pi().sqrt() * primes)


FINE = 0.0005


def verdict(m):
    gate = S ** 2 * arb(m + 8).log() / 2 - arb(1) / 2
    if not gate > 0:
        return {'step': m, 'verdict': 'Undecided', 'reason': 'kappa gate closed'}
    A, B = centre(m), scheduled_radius(m)
    if A - B > 0:
        v = 'Positive'
    elif A + B < 0:
        v = 'Negative'
    elif A - B <= 0 and A + B >= 0:
        v = 'Undecided'
    else:
        v = None
    return {'step': m, 'centre_A': A.str(10), 'radius_B': B.str(10), 'A_minus_B': (A - B).str(6), 'verdict': v}


if __name__ == '__main__':
    ctx.prec = 128
    steps = [int(x) for x in sys.argv[1:]] or [35, 36, 37, 38]
    rows = [verdict(m) for m in steps]
    for r in rows:
        print(f"{r['step']}: {r['verdict'] or 'not decided by the enclosure'}  A = {r.get('centre_A')}  B = {r.get('radius_B')}",
              flush=True)
    print(json.dumps({'request': {'S': S, 'centres': [14, 21], 'coefficients': [1, -1]}, 'steps': rows}, indent=1))
    sys.exit(0 if all(r['verdict'] for r in rows) else 1)
