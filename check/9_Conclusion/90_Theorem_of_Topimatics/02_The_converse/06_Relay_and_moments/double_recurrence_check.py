"""Replay the counts from Euler for the product zeta(s+b) zeta(s-b).

The intermediate disk, shifted by +b or -b, contains the small disk
and is contained in the large one. The two counts of one therefore designate
the same simple zero of zeta. The symmetry fixes it. Its ordinate stays symbolic.
"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse

import json
from fractions import Fraction

from flint import acb, ctx

from certify_cell_by_euler import decide, prime_jet, prime_tail, rational


def main():
    degree, limit = 120, 200000
    ctx.prec, ctx.cap = 384, degree + 1
    height = "113/8"
    anchor = acb(20, rational(height))
    polynomial, powers, psi = prime_jet(anchor, limit, degree)
    tail = prime_tail(limit, psi)
    inner, outer = Fraction(1, 16), Fraction(1, 8)
    radius = (inner + outer) / 2
    counts = [decide(polynomial, anchor, "1/2", height, str(r), tail, degree)
              for r in (inner, outer)]
    if any(disk["count_with_multiplicity"] != 1 for disk in counts):
        raise ArithmeticError("Both counts of one are required.")

    controls = []
    for b in (Fraction(0), (outer - inner) / 2):
        if radius - abs(b) < inner or radius + abs(b) > outer:
            raise ArithmeticError("The shifted disks leave the certificate.")
        # The centred ordinates are +ib and -ib, so their second moment
        # is -2 b^2. The discriminant is invariant under recentring.
        centered_second = -2 * b**2
        controls.append(dict(shift=str(b), count_with_multiplicity=2,
                             distinct_points=1 if b == 0 else 2,
                             centered_second_moment=str(centered_second),
                             discriminant=str(2 * centered_second)))
    print(json.dumps(dict(product="zeta(s+b) * zeta(s-b)", height=height,
                          degree=degree, cutoff=limit, bits=ctx.prec,
                          prime_powers=powers, zeta_disks=counts,
                          product_disk_radius=str(radius), controls=controls),
                     indent=2))


if __name__ == "__main__":
    main()
