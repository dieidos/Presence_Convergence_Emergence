"""Recompute absolute N(T) from the jet of the primes at caller-specified heights."""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from pathlib import Path
import sys

from flint import acb, acb_poly, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail, rational, truncation_errors


def count_at(height, anchor, poly, tail, degree):
    t = rational(height)
    left, right = Fraction(1, 2), Fraction(2)
    center = acb(rational((left + right) / 2), t)
    local = poly(acb_poly([center - anchor, 1]))
    length = max(abs(acb(rational(x), t) - anchor).upper() for x in (left, right))
    error = sum(truncation_errors(anchor, length, tail, degree))
    pad = arb(0, error.upper())

    def zeta(x):
        return (local(x - center.real) + acb(pad, pad)) / acb(x - 1, t)

    @lru_cache(maxsize=None)
    def value(x):
        return zeta(rational(x))

    # At 2+it, Re(zeta)>0 for all t, by sum_{n>=2} n^{-2}<1.
    start = value(right)
    if not start.real > 0:
        raise ArithmeticError("initial branch unresolved")
    leaves = []

    def increment(a, b, depth):
        image = zeta(rational(a).union(rational(b)))
        if not image.contains(0):
            angle = (value(b) / value(a)).arg()
            if angle.is_finite() and abs(angle) < arb.pi():
                leaves.append([str(a), str(b)])
                return angle
        if depth == 0:
            raise ArithmeticError("nonvanishing of the horizontal segment unresolved")
        middle = (a + b) / 2
        return increment(a, middle, depth - 1) + increment(middle, b, depth - 1)

    argument = start.arg() + increment(right, left, 20)
    theta = acb(rational("1/4"), t / 2).lgamma().imag - t * arb.pi().log() / 2
    ball = 1 + (theta + argument) / arb.pi()
    count = ball.unique_fmpz()
    if count is None or count < 0:
        raise ArithmeticError("no unique nonnegative count")
    return {"T": str(height), "N": int(count), "count_ball": ball.str(16),
            "zero_free_segments": leaves, "jet_error": error.str(12)}


def prepare(middle):
    degree, cutoff = 120, 200000
    ctx.prec, ctx.cap = 384, degree + 1
    anchor = acb(20, rational(middle))
    poly, terms, psi = prime_jet(anchor, cutoff, degree)
    tail = prime_tail(cutoff, psi)
    metadata = {"anchor": ["20", str(middle)], "degree": degree, "prime_cutoff": cutoff,
                "prime_powers": terms, "bits": ctx.prec, "log_tail": tail.str(12)}
    return metadata, lambda t: count_at(t, anchor, poly, tail, degree)


def run(heights):
    if not heights or min(heights) <= 0:
        raise ValueError("require positive heights")
    metadata, count = prepare((min(heights) + max(heights)) / 2)
    return {**metadata, "counts": [count(t) for t in heights]}


def search(rank):
    if rank < 1:
        raise ValueError("the zero number starts at one")
    def proposed(t):
        # The gamma term suggests heights. Only absolute prime-side counts certify them.
        theta = acb(rational("1/4"), arb(t) / 2).lgamma().imag - arb(t) * arb.pi().log() / 2
        return 1 + theta / arb.pi() > rank
    low, high = 1, 2
    while not proposed(high):
        low, high = high, 2 * high
    while high - low > 1:
        middle = (high + low) // 2
        if proposed(middle):
            high = middle
        else:
            low = middle
    metadata, count = prepare(high)
    rows, cuts = [], {}
    for j in range(33):
        # Finite search inside one Taylor disk; failure leaves the request open.
        t = high + ((j + 1) // 2 if j % 2 else -(j // 2))
        if t <= 0:
            continue
        try:
            row = count(Fraction(t))
        except ArithmeticError as exc:
            rows.append({"T": str(t), "reason": str(exc)})
            continue
        rows.append(row)
        cuts.setdefault(row["N"], t)
        if all(n in cuts for n in (rank - 1, rank, rank + 1)):
            a, c, b = (cuts[n] for n in (rank - 1, rank, rank + 1))
            if not a < c < b:
                raise ArithmeticError("counts inconsistent with height ordering")
            return {**metadata, "imposed_zero_number": rank, "state": "received", "counts": rows,
                    "stable_block": [a, b], "fixed_neighbour": [c, b], "requested_remainder": [a, c]}
    return {**metadata, "imposed_zero_number": rank, "state": "undecided", "counts": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("heights", type=Fraction, nargs="*")
    parser.add_argument("--rank", type=int, help="search for a stable pair from the absolute zero number alone")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    if (args.rank is not None) == bool(args.heights):
        parser.error("give either a zero number or positive heights")
    result = run(args.heights) if args.rank is None else search(args.rank)
    report = json.dumps(result, ensure_ascii=False, indent=2) + "\n"
    if args.output:
        args.output.write_text(report, encoding="utf-8")
    else:
        print(report, end="")
