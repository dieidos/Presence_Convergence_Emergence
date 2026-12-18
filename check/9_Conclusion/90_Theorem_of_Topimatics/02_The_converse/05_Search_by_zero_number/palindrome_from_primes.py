"""Read a stable double cell from prime-power contour moments or recount a half-cell."""
from fractions import Fraction
import json
from pathlib import Path
import sys

from flint import acb, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail, rational
from cell_moments_by_euler import contour


def factor_count(request, lo, hi, width):
    """Independent winding count on exactly the unshifted rectangle."""
    from lens import winding
    from verify import EulerMaclaurin, N, ORDER
    ctx.prec = 128
    left, right = Fraction(1, 2) - width, Fraction(1, 2) + width
    corners = [acb(rational(x), rational(y)) for x, y in
               ((left, lo), (right, lo), (right, hi), (left, hi), (left, lo))]
    edges = [lambda u, a=a, b=b: a + u*(b-a) for a, b in zip(corners, corners[1:])]
    panels = [16 * (1 << j) for j in range(request["budget"].bit_length())]
    receipt = winding(EulerMaclaurin().value, edges, panels)
    return {"request": {"local_palindrome": request}, "method": "Euler–Maclaurin",
            "order": ORDER, "cutoff": N, "precision_bits": ctx.prec, **receipt}


def read(request, cut=None):
    lo, hi, width = map(Fraction, request["rectangle"])
    budget = request["budget"]
    shift = request.get("product_shift")
    shifts = [Fraction(0)] if shift is None else [Fraction(shift), -Fraction(shift)]
    if not (0 < lo < hi and 0 < width <= Fraction(1, 2) and 0 < budget <= 1024):
        raise ValueError("invalid rectangle or subdivision budget")
    if any(abs(b) > Fraction(1, 2) for b in shifts):
        raise ValueError("shift outside the local Taylor cover")
    if cut == "factor":
        if shift is not None:
            raise ValueError("factor count requires unshifted zeta")
        return factor_count(request, lo, hi, width)
    degree, cutoff = 120, 200000
    ctx.prec, ctx.cap = 384, degree + 1
    mid = (hi + lo) / 2
    anchor = acb(20, rational(mid))
    poly, powers, psi = prime_jet(anchor, cutoff, degree)
    tail = prime_tail(cutoff, psi)
    center, h = Fraction(1, 2), (hi - lo) / 2
    if cut == "height":
        h /= 2
        mid -= h
    elif cut == "abscissa":
        width /= 2
        center -= width
    elif cut is not None:
        raise ValueError("unknown cut")
    record = {"request": {"local_palindrome": request}, "state": "undecided",
              "prime_powers": powers, "precision_bits": ctx.prec}
    subdivisions = 1
    while subdivisions <= budget:
        rows = [contour(poly, anchor, acb(rational(center + b), rational(mid)),
                        rational(width), rational(h), tail, degree, subdivisions) for b in shifts]
        if all(row is not None for row in rows):
            # Each translated contour uses the same relative coordinate as the original.
            # Logarithmic derivatives add for the product, including multiplicities.
            p0, p1, p2 = (sum(row[n] for row in rows) for n in range(3))
            count = p0.real.unique_fmpz()
            if not p0.imag.contains(0):
                raise ArithmeticError("nonreal winding number")
            record.update(subdivisions=subdivisions, count=None if count is None else int(count))
            if cut is not None and count is not None:
                return {**record, "cut": cut, "state": "count_verified"}
            if cut is None and count is not None:
                if count != 2:
                    return record
                if not (p1.imag.contains(0) and p2.imag.contains(0)):
                    raise ArithmeticError("moment violates mirror symmetry")
                delta = 2 * p2.real - p1.real**2
                record["discriminant"] = [delta.lower().str(16), delta.upper().str(16)]
                if delta > 0 or delta < 0 or delta.is_zero():
                    record["state"] = "fixed" if delta >= 0 else "exchange"
                    return record
        subdivisions *= 2
    return record


if __name__ == "__main__":
    print(json.dumps(read(json.loads(sys.argv[1]), *sys.argv[2:])))
