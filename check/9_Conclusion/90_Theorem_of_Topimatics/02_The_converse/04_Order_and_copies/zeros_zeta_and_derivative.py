"""Count zeros of zeta and its derivative on the same contours from one prime jet."""
import json
from pathlib import Path
import sys

from flint import acb, acb_poly, arb, ctx

import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from lens import winding

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail, rational, truncation_errors


def check_disk(poly, anchor, tail, degree, real, height, radius):
    c, r = acb(rational(real), rational(height)), rational(radius)
    if not abs(c - 1) > r:
        raise ValueError("disk must exclude the pole")
    local = poly(acb_poly([c - anchor, 1]))
    # F = (s-1)ζ. The zeros of B = (s-1)F' - F are precisely those of ζ'
    # on these disks. Cauchy's estimate on the enlarged disk bounds F'-P'.
    extra = arb(1) / 4
    error = sum(truncation_errors(anchor, abs(c - anchor) + r + extra, tail, degree))
    b_poly = acb_poly([c - 1, 1]) * local.derivative() - local
    b_error = error * (1 + (abs(c - 1) + r) / extra)
    arcs = [lambda t: r * acb(0, 2 * arb.pi() * t).exp()]

    def count(p, e):
        pad = arb(0, e.upper())
        return winding(lambda w: p(w) + acb(pad, pad), arcs, (64, 256, 1024, 4096, 16384))

    return {"centre": [real, height], "radius": radius,
            "zeta": count(local, error), "derivative": count(b_poly, b_error)}


def run():
    degree, cutoff = 120, 200000
    ctx.prec, ctx.cap = 384, degree + 1
    anchor = acb(20, 22)
    poly, n, psi = prime_jet(anchor, cutoff, degree)
    tail = prime_tail(cutoff, psi)
    # The two small disks are disjoint and strictly inside the large one.
    disks = [check_disk(poly, anchor, tail, degree, *d) for d in
             [("3/2", "22", "2"), ("1/2", "21", "1/8"), ("5/2", "93/4", "1/8")]]
    counts = [(d["zeta"]["count"], d["derivative"]["count"]) for d in disks]
    if counts != [(1, 1), (1, 0), (0, 1)]:
        raise ArithmeticError(f"expected counts not certified: {counts}")
    return {"anchor": [20, 22], "degree": degree, "prime_cutoff": cutoff,
            "prime_powers": n, "precision_bits": ctx.prec, "disks": disks,
            "number_of_common_points_in_parent_disk": 0}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
