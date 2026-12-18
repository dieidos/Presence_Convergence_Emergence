"""Certified upper bound of a_psi = max over 0 <= y <= 1 of |Re psi(1/4 + i y)| (Theorem W; used as 4.2283 in mv.py
for Proposition 5.4.a), in ball arithmetic (python-flint / Arb). Two independent certificates:

1. Endpoints and monotonicity. For x > 0, Re psi(x + i y) = psi(x) + sum_{n >= 0} y^2 / ((n + x)((n + x)^2 + y^2)),
   every term of which is >= 0 and increasing in y >= 0. So on [0, 1], Re psi(1/4 + i y) lies between psi(1/4) and
   Re psi(1/4 + i), and a_psi = max(|psi(1/4)|, |Re psi(1/4 + i)|). Both endpoints are evaluated in balls, and
   psi(1/4) is checked against its closed form -(gamma + pi/2 + 3 log 2).
2. Validated subdivision, without the monotonicity: [0, 1] is covered by intervals, bisected until the ball
   evaluation of |Re psi(1/4 + i Y)| on the whole interval Y is below the bound.

Prints one JSON line: the bound, the enclosures, the number of intervals and the seconds."""
import json
import sys
import time

from flint import acb, arb, ctx

ctx.prec = 128
BOUND = arb("4.2283")
QUARTER = arb(1) / 4


def re_psi(y):
    """Ball enclosing Re psi(1/4 + i y) for every y in the ball (or interval) y."""
    return acb(QUARTER, y).digamma().real


def endpoints():
    psi0 = acb(QUARTER).digamma().real
    closed = -(arb.const_euler() + arb.pi() / 2 + 3 * arb(2).log())
    if not (psi0 - closed).contains(0):
        sys.exit("psi(1/4) does not contain its closed form")
    psi1 = re_psi(arb(1))
    if not (psi1 > psi0):
        sys.exit("Re psi(1/4 + i) is not above psi(1/4)")
    upper = max(abs(psi0).upper(), abs(psi1).upper())
    return psi0, psi1, upper


def subdivision(lo=arb(0), hi=arb(1), depth=0, out=None):
    """Bisect [lo, hi] until |Re psi(1/4 + iY)| <= BOUND on each interval Y; returns the intervals and the max."""
    out = [] if out is None else out
    y = arb(lo).union(arb(hi))
    v = abs(re_psi(y)).upper()
    if v <= BOUND:
        out.append(v)
        return out
    if depth > 40:
        sys.exit(f"subdivision does not close near y = {lo}")
    mid = (lo + hi) / 2
    subdivision(lo, mid, depth + 1, out)
    subdivision(mid, hi, depth + 1, out)
    return out


def main():
    t0 = time.time()
    psi0, psi1, upper = endpoints()
    pieces = subdivision()
    sub_upper = max(pieces)
    ok = upper <= BOUND and sub_upper <= BOUND
    print(json.dumps({
        "declared_bound": "4.2283",
        "psi_quarter": psi0.str(20, radius=False),
        "re_psi_quarter_plus_i": psi1.str(20, radius=False),
        "a_psi_upper_by_monotonicity": upper.str(12, radius=False),
        "a_psi_upper_by_subdivision": sub_upper.str(12, radius=False),
        "subdivision_intervals": len(pieces),
        "bound_holds": bool(ok),
    }, ensure_ascii=False))
    print(f"seconds {time.time() - t0:.2f}", file=sys.stderr)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
