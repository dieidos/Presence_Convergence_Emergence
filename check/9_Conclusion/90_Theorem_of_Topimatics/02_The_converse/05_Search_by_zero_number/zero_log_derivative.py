"""Continuation of (s-m)ζ'/ζ, m being the exact barycentre of the cell of the verification rectangle."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from flint import acb, arb, ctx
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from zero_recurrence import arithmetic_receipt

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail, rational
from cell_moments_by_euler import contour


def period(parent, lower):
    degree, limit = 120, 200000
    ctx.prec, ctx.cap = 384, degree+1
    centers = [(a+b)/2 for a, b in (parent, lower)]
    anchor = acb(20, rational(centers[0]))
    poly, powers, psi = prime_jet(anchor, limit, degree)
    tail = prime_tail(limit, psi)
    rows = []
    for sub in (1, 2, 4, 8, 16, 32, 64, 128, 256):
        heights = []
        for band, center, number in zip((parent, lower), centers, (2, 1)):
            h = rational(center)
            p = contour(poly, anchor, acb(arb(1)/2, h), arb(1)/2,
                        rational((band[1]-band[0])/2), tail, degree, sub)
            if p is None or p[0].real.unique_fmpz() != number:
                break
            if not all(z.imag.contains(0) for z in p[:2]):
                raise ArithmeticError("contour symmetry")
            heights.append(h + p[1].real/number)
        if len(heights) == 2:
            # On each stable contour the barycentre has real part 1/2.
            # The lower contour contains one simple zero. Its H-period
            # divided by 2πi is that zero MINUS THE PARENT barycentre.
            imaginary = heights[1]-heights[0]
            rows.append(dict(subdivisions=sub, height_m=str(heights[0]),
                             height_low_zero=str(heights[1]), im_period=str(imaginary),
                             strictly_negative=bool(imaginary < 0)))
            if imaginary < 0:
                break
    return dict(degree=degree, prime_cutoff=limit, prime_powers=powers, bits=ctx.prec,
                half_width="1/2", attempts=rows)


def run(rank):
    counts = arithmetic_receipt(rank)
    designation = counts["designation"]
    result = dict(request={"log_derivative_rank": rank}, counts=counts, state="undecided")
    if designation["state"] not in ("received", "pair"):
        return result
    result["centre_m"] = "exact spectral barycentre of the last_band of the verification rectangle"
    result["normalised_parent_period"] = 0
    if designation["state"] == "received":
        result.update(state="singleton_continuation", value_at_m=1)
    elif counts["state"] == "identity_refuted":
        parent = tuple(map(Fraction, designation["last_band"]["band"]))
        lower = tuple(map(Fraction, counts["sub_contours"][-1]["band"]))
        result.update(state="continuation_refused", low_residue="(a-b)/2", high_residue="(b-a)/2",
                      obstruction="two strictly separated heights")
        # The integer counts alone suffice for refusal. Higher cells can
        # exceed the Taylor disk of the optional moment calculation.
        # Farthest corner is horizontally 20 from the prime jet anchor;
        # contour() reserves a further 1/4 for its Cauchy derivative bound.
        if 20**2 + ((parent[1]-parent[0])/2)**2 < (32-Fraction(1, 4))**2:
            result["check_by_moments"] = period(parent, lower)
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    print(json.dumps(run(parser.parse_args().rank)))
