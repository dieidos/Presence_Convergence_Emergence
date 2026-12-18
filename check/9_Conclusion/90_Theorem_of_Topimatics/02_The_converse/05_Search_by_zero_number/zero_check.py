"""Count zeros in proper upper-half-plane disks by certified FLINT zero indexing."""

import argparse
from fractions import Fraction
import json
from pathlib import Path

import flint
from flint import acb, arb, ctx, fmpq


def ball(value):
    return arb(fmpq(value.numerator, value.denominator))


def count_disk(x, y, radius):
    if radius <= 0 or y <= radius:
        raise ValueError("expected a disk in the open upper half-plane")
    # Extend the strip beyond the circumference, including non-dyadic endpoints.
    low = max(Fraction(0), y - radius - 1)
    high = y + radius + 1
    start = ball(low).zeta_nzeros().unique_fmpz()
    end = ball(high).zeta_nzeros().unique_fmpz()
    if start is None or end is None:
        raise ArithmeticError("zero count at a strip endpoint is ambiguous")
    center = acb(ball(x), ball(y))
    r = ball(radius)
    candidates = []
    for index in range(int(start) + 1, int(end) + 1):
        zero = acb.zeta_zero(index)
        distance = abs(zero - center)
        if distance < r:
            inside = True
        elif distance > r:
            inside = False
        else:
            raise ArithmeticError(f"zero {index} is not separated from the boundary")
        candidates.append({"index": index, "ordinate": zero.imag.str(22),
                           "distance": distance.str(22), "inside": inside})
    return {"sigma": str(x), "height": str(y), "radius": str(radius),
            "band": [str(low), str(high)], "N_at_bounds": [int(start), int(end)],
            "candidates": candidates, "count": sum(z['inside'] for z in candidates)}


def check(req):
    x, y, r = (Fraction(req[k]) for k in ("sigma", "height", "radius"))
    if r <= 0:
        raise ValueError("expected a positive radius")
    needed = r + abs(x - Fraction(1, 2))
    # The bit lengths locate the power of two on either side of this ratio.
    power = needed.numerator.bit_length() - needed.denominator.bit_length()
    envelope = Fraction(2) ** power
    if envelope < needed:
        envelope *= 2
    return {"id": req["id"], "disk": count_disk(x, y, r),
            "envelope": count_disk(Fraction(1, 2), y, envelope)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("requests", type=Path)
    args = parser.parse_args()
    ctx.prec = 160
    requests = json.loads(args.requests.read_text(encoding="utf-8"))
    print(json.dumps({"precision_bits": ctx.prec, "python_flint": flint.__version__,
                      "results": [check(req) for req in requests]}, indent=2))
