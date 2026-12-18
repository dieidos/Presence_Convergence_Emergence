"""Produce the receipts without a table of zeros. Usage: python verify.py

C8 bounds the primes used to reconstruct log(n), C9 counts the nodes,
C10 gives the precision and C12 the base of the contour refinement. The margins
are outputs of ball arithmetic. The Arb rank check comes after the
production. It shares the interval library with this one.
"""
import json
import sys
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path

from flint import acb, arb, ctx

sys.path.insert(0, str(Path(__file__).resolve().parent))   # public copy of the disk check, next to this file
from cohomology_transmission_check import _prime_zeta_evaluator, check_zeta_disk


def receive_disk(real, height, radius):
    """The parameters of the receiving disc depend only on the request."""
    half = Fraction(1, 2)
    receiver_radius = radius + abs(real - half)
    source = check_zeta_disk(real, height, radius)
    receiver = check_zeta_disk(half, height, receiver_radius)
    return {
        "request": source,
        "verifier": receiver,
        "occurrence_identified_and_fixed": source["zero_count"] == receiver["zero_count"] == 1,
    }


def band_receipt(low, high, cutoff, bits):
    """Certify a band of integer heights, without assuming its count."""
    if not 1 <= low < high:
        raise ValueError("The band must lie above the pole.")
    with ctx.workprec(bits):
        # Contour with real parts [-1/4,5/4]. On its discs of radius 1/4,
        # Re(s) >= -1/2 and |s+j|² <= (66/4)² + (high+1/4)² for 0 <= j <= 15.
        bound = 1 + isqrt(66**2 + (4*high + 1)**2) // 4
        evaluate = _prime_zeta_evaluator(cutoff, 8, bound, Fraction(3, 2))

        def ball(q):
            return arb(q.numerator) / q.denominator

        @lru_cache(maxsize=None)
        def at(x, y):
            return evaluate(acb(ball(x), ball(y)))[0]

        leaves = 0

        def increment(a, b, depth=0):
            nonlocal leaves
            midpoint = tuple((x + y) / 2 for x, y in zip(a, b))
            s = acb(ball(a[0]).union(ball(b[0])), ball(a[1]).union(ball(b[1])))
            centre = acb(ball(midpoint[0]), ball(midpoint[1]))
            direct, derivative = evaluate(s)
            enclosure = at(*midpoint) + (s - centre) * derivative
            start = at(*a)
            # If the whole image lies in the open half-plane oriented by the
            # starting point, the principal argument gives the exact variation.
            if any((box * start.conjugate()).real > 0 for box in (direct, enclosure)):
                leaves += 1
                return (at(*b) * start.conjugate()).arg()
            if depth >= 20:
                raise ArithmeticError(f"Undecided contour on {a}, {b}")
            return increment(a, midpoint, depth+1) + increment(midpoint, b, depth+1)

        left, right = Fraction(-1, 4), Fraction(5, 4)
        corners = [(left, Fraction(low)), (right, Fraction(low)),
                   (right, Fraction(high)), (left, Fraction(high)), (left, Fraction(low))]
        turns = sum((increment(a, b) for a, b in zip(corners, corners[1:])), arb(0)) / (2*arb.pi())
        integer = turns.unique_fmpz()
        if integer is None:
            raise ArithmeticError(f"Undecided count: {turns}")

        # On the critical line xi is real. The factor s(s-1)/2 is
        # strictly negative: removing it preserves the sign changes.
        brackets = []
        samples = []
        last_signed = None
        for k in range(4*low, 4*high+1):
            t = Fraction(k, 4)
            s = acb(arb(1)/2, ball(t))
            value = (s/2).gamma() * (-s/2 * arb.pi().log()).exp() * at(Fraction(1, 2), t)
            if not value.imag.contains(0):
                raise ArithmeticError("The ball of the completed function misses the real axis.")
            sign = 1 if value.real > 0 else -1 if value.real < 0 else 0
            samples.append({1: "+", -1: "-", 0: "?"}[sign])
            if sign:
                if last_signed is not None and sign != last_signed[1]:
                    brackets.append([last_signed[0], str(t)])
                last_signed = (str(t), sign)
        if len(brackets) > int(integer):
            raise ArithmeticError("The number of sign changes exceeds the contour count.")
        return {
            "band": [low, high], "prime_cutoff": cutoff, "bits": bits,
            "certified_segments": leaves, "winding": str(turns),
            "count_with_multiplicity": int(integer),
            "step_of_readings_on_the_line": "1/4", "signs": "".join(samples),
            "open_intervals": brackets, "all_fixed_simple": len(brackets) == int(integer),
        }


if __name__ == "__main__":
    target = receive_disk(Fraction(9, 16), Fraction(2533, 25), Fraction(1, 8))
    empty = receive_disk(Fraction(9, 10), Fraction(2533, 25), Fraction(1, 64))
    wider = check_zeta_disk(Fraction(1, 2), Fraction(2533, 25), Fraction(1, 4))
    runs = [band_receipt(120, 128, 48, 112), band_receipt(120, 128, 64, 160)]
    if (runs[0]["count_with_multiplicity"], runs[0]["open_intervals"]) != (
            runs[1]["count_with_multiplicity"], runs[1]["open_intervals"]):
        raise ArithmeticError("The two count computations diverge.")
    coverage = band_receipt(1, 128, 64, 160)
    with ctx.workprec(160):
        control = []
        for row in (runs[1], coverage):
            low, high = row["band"]
            before = arb(low).zeta_nzeros().unique_fmpz()
            after = arb(high).zeta_nzeros().unique_fmpz()
            if before is None or after is None or after-before != row["count_with_multiplicity"]:
                raise ArithmeticError("The external check of the count did not succeed.")
            control.append({"band": [low, high], "cumulative_count_before": int(before),
                            "cumulative_count_after": int(after)})
    print(json.dumps({
        "imposed_disc": target, "empty_control": empty, "verifier_radius_one_quarter": wider,
        "imposed_band": runs, "band_control_1_128": coverage, "arb_cross_check": control,
    }, indent=2, ensure_ascii=False))
