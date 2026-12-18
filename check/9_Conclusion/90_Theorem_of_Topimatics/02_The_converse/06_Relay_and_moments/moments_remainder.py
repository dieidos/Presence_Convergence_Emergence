"""Subtract a certified singleton in the parent contour's ordinate coordinate."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import json
import sys
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx
from certify_cell_by_euler import rational


def subtract(parent, singleton):
    ctx.prec = min(parent["bits"], singleton["bits"])
    lo, hi, width = map(Fraction, parent["rectangle"])
    a, cut, w = map(Fraction, singleton["rectangle"])
    p, s = (proof["attempts"][-1] for proof in (parent, singleton))
    if not (width == w and s["count"] == 1):
        raise ValueError("Incompatible contours or counts")

    def moment(row, n):
        left, right = row["moments"][n]
        return arb(left).union(arb(right))

    if p["count"] == 2:
        if not (lo == a < cut < hi or lo < a < cut == hi):
            raise ValueError("The precedent must be one end of the parent")
        # p1 is measured from the centre of each rectangle. Restore the
        # two absolute sums before subtracting the precedent's first moment.
        donor = moment(s, 1) + rational((a + cut) / 2)
        other = moment(p, 1) + rational(lo + hi) - donor
        target = (cut, hi) if a == lo else (lo, a)
        other = other.intersection(rational(target[0]).union(rational(target[1])))
        return {"precedent_height": [donor.lower().str(15), donor.upper().str(15)],
                "remaining_height": [other.lower().str(15), other.upper().str(15)]}
    if not (p["count"] == 3 and lo == a < cut < hi):
        raise ValueError("Expected a triple and its lower singleton")

    # Both moments of the pair use the parent's origin. Stability and count
    # one imply that the singleton ordinate is real.
    x = moment(s, 1) + rational(str((cut - hi) / 2))
    first = moment(p, 1) - x
    second = moment(p, 2) - x**2
    delta = 2*second - first**2
    return dict(origin=str((lo+hi)/2), singleton=x.str(15), first=first.str(15),
                second=second.str(15), discriminant=delta.str(15),
                lower=delta.lower().str(15), upper=delta.upper().str(15),
                verdict="both_fixed" if delta > 0 else "mirror_exchanges" if delta < 0 else "undecided")


if __name__ == "__main__":
    print(json.dumps(subtract(*json.loads(Path(sys.argv[1]).read_bytes()))))
