"""Produce an isolating disk for a zero number in an imposed finite band, using prime arithmetic."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import argparse
from fractions import Fraction
from functools import lru_cache
import json

from flint import acb, arb, ctx

from verify import EulerMaclaurin, rational


def contour_count(em, low, high, node_budget, regularize=False):
    nodes = 0

    def value(s):
        z = em.value(s)
        return (s-1)*z if regularize else z

    @lru_cache(maxsize=None)
    def at(x, y):
        return value(acb(rational(x), rational(y)))

    def increment(a, b):
        nonlocal nodes
        nodes += 1
        if nodes > node_budget:
            raise ArithmeticError("contour budget exhausted")
        box = acb(rational(a[0]).union(rational(b[0])), rational(a[1]).union(rational(b[1])))
        image = value(box)
        if not image.real.contains(0) or not image.imag.contains(0):
            delta = (at(*b) / at(*a)).arg()
            if delta.is_finite() and abs(delta) < arb.pi():
                return delta
        middle = tuple((x+y)/2 for x,y in zip(a,b))
        return increment(a,middle) + increment(middle,b)

    # All nontrivial zeros of positive height are inside this horizontal width.
    left, right = Fraction(-1,4), Fraction(5,4)
    corners = [(left,low), (right,low), (right,high), (left,high), (left,low)]
    angle = sum((increment(a,b) for a,b in zip(corners, corners[1:])), arb(0))
    total = (angle/(2*arb.pi())).unique_fmpz()
    if total is None or total < 0:
        raise ArithmeticError("total contour count unresolved")
    return int(total), nodes


def band_receipt(low, high, node_budget):
    if not 0 < low < high:
        raise ValueError("expected two positive, increasing rational heights")
    em = EulerMaclaurin()
    total, nodes = contour_count(em, low, high, node_budget)

    @lru_cache(maxsize=None)
    def sign(t):
        s = acb(rational("1/2"), rational(t))
        xi = s*(s-1)/2 * (s/2).gamma() * (-s*arb.pi().log()/2).exp() * em.value(s)
        if not xi.imag.contains(0):
            raise ArithmeticError("inconsistent completed zeta on the critical line")
        return 1 if xi.real > 0 else -1 if xi.real < 0 else 0

    if total == 0:
        return 0, [], nodes, 0
    n = 1
    while n+1 <= node_budget:
        previous, intervals = None, []
        for j in range(n+1):
            t = low + (high-low)*j/n
            value = sign(t)
            if value:
                if previous and previous[1] != value:
                    intervals.append((previous[0],t))
                previous = (t,value)
        if len(intervals) == total:
            return int(total), intervals, nodes, n+1
        if len(intervals) > total:
            raise ArithmeticError("more disjoint sign changes than zeros in the band")
        n *= 2
    raise ArithmeticError("line sampling budget exhausted")


def produce(low, high, rank, budget):
    result = {"band": [str(low), str(high)], "relative_zero_number": rank, "budget_per_step": budget}
    if rank < 1:
        raise ValueError("the zero number starts at one")
    try:
        total, intervals, nodes, samples = band_receipt(low, high, budget)
    except (ArithmeticError, RecursionError) as e:
        return {**result, "state": "undecided", "reason": str(e)}
    result.update(count=total, contour_nodes=nodes, line_readings=samples,
                  intervals=[[str(a),str(b)] for a,b in intervals])
    if rank > total:
        return {**result, "state": "rank_absent"}
    a, b = intervals[rank-1]
    # The total count is exhausted by disjoint intervals with sign changes.
    # Each contains one simple zero on the line; its open diameter disk has the same singleton.
    return {**result, "state": "received",
            "disk": {"sigma": "1/2", "height": str((a+b)/2), "radius": str((b-a)/2)}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bottom", type=Fraction)
    parser.add_argument("top", type=Fraction)
    parser.add_argument("rank", type=int)
    parser.add_argument("--budget", type=int, default=16384)
    args = parser.parse_args()
    ctx.prec = 128
    print(json.dumps(produce(args.bottom,args.top,args.rank,args.budget), ensure_ascii=True, indent=2))
