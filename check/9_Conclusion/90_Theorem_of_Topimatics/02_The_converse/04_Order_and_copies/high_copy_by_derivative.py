"""Check a named copy of the upper zero of ζ in the imposed parent [20,26]."""
import argparse
import json
from pathlib import Path
import sys

from flint import acb, acb_poly, acb_series, arb, ctx

import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from lens import winding

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail, truncation_errors
from cell_moments_by_euler import contour


def corners(half_width, low, high):
    return [acb(-half_width, low), acb(half_width, low),
            acb(half_width, high), acb(-half_width, high)]


def edges(points):
    return [lambda t, a=a, b=b: a + (b-a)*t
            for a, b in zip(points, points[1:] + points[:1])]


CELL = {"function": "zeta", "heights": [20, 26], "half_width": "1/8",
        "point": "highest_zero"}


def validate(mandate):
    if not isinstance(mandate, dict) or set(mandate) != set(CELL) | {"copy"}:
        raise ValueError("invalid verification rectangle fields")
    if any(mandate[k] != expected for k, expected in CELL.items()) or not all(
            type(v) is int for v in mandate["heights"]):
        raise ValueError("cell or point outside the verification rectangle")
    if type(mandate["copy"]) is not int or mandate["copy"] < 1:
        raise ValueError("a strictly positive integer copy number is required")


def prime_counts(mandate):
    lo, hi = mandate["heights"]
    degree, cutoff = 120, 200000
    ctx.prec, ctx.cap = 384, degree + 1
    width = arb(mandate["half_width"])
    midpoint = arb(lo+hi)/2
    centre, anchor = acb(arb(1)/2, midpoint), acb(20, midpoint)
    height = arb(hi-lo)/2
    parent = corners(width, -height, height)
    upper = corners(width, 0, height)
    poly, powers, psi = prime_jet(anchor, cutoff, degree)
    tail = prime_tail(cutoff, psi)

    # A winding number and a discriminant have independent precision requirements.
    moments = contour(poly, anchor, centre, width, height, tail, degree, 4)
    delta = 2*moments[2].real - moments[1].real**2 if moments is not None else None

    # F = (s-1)ζ, B = (s-1)F' - F = (s-1)^2 ζ'. The rectangle excludes 1.
    # Cauchy's inequality on the enlarged disk propagates the error of the jet of the primes.
    local = poly(acb_poly([centre-anchor, 1]))
    extra = arb(1)/4
    length = max(abs(centre+w-anchor).upper() for w in parent)
    error = sum(truncation_errors(anchor, length+extra, tail, degree))
    factor = max(abs(centre+w-1).upper() for w in parent)
    b_poly = acb_poly([centre-1, 1])*local.derivative() - local

    def count(p, err, region):
        pad = arb(0, err.upper())
        return winding(lambda w: p(w) + acb(pad, pad), edges(region), (64, 256, 1024))

    f_count = count(local, error, parent)
    b_count = count(b_poly, error*(1+factor/extra), parent)
    upper_count = count(local, error, upper)
    ctx.prec = 128  # Archived decimal endpoints are printed at this precision.
    diagnostic = {"state": "undecided"}
    if delta is not None:
        diagnostic = {"discriminant": [delta.lower().str(15), delta.upper().str(15)], "state": "undecided"}
        if f_count["count"] == 2:
            if delta > 0:
                diagnostic["state"] = "two_distinct_real_ordinates"
            elif delta < 0:
                diagnostic["state"] = "exchanged_pair"
            elif delta.is_zero():
                diagnostic["state"] = "double_point"
    return {"jet": {"anchor": [20, 23], "degree": degree, "prime_cutoff": cutoff,
                    "prime_powers": powers, "precision_bits": 384},
            "moments_at_four_subdivisions": diagnostic,
            "counts_from_primes": {"zeta_parent": f_count, "derivative_parent": b_count,
                                   "zeta_upper_half": upper_count}}


def reference_counts(mandate, square_control=False):
    # Independent Arb implementation of ζ and its derivative, without the prime jet.
    ctx.prec = 128
    width = arb(mandate["half_width"])
    lo, hi = mandate["heights"]
    centre = acb(arb(1)/2, arb(lo+hi)/2)
    height = arb(hi-lo)/2
    parent = edges([centre+w for w in corners(width, -height, height)])
    upper = edges([centre+w for w in corners(width, 0, height)])
    panels = (64, 256, 512, 1024)

    def derivative(s):
        return acb_series([s, 1], prec=2).zeta()[1]

    result = {"zeta_parent": winding(lambda s: s.zeta(), parent, panels),
              "derivative_parent": winding(derivative, parent, panels),
              "zeta_upper_half": winding(lambda s: s.zeta(), upper, panels)}
    if square_control:
        result["derivative_of_zeta_squared_upper_half"] = winding(
            lambda s: 2*s.zeta()*derivative(s), upper, panels)
    return result


def verdict(mandate, counts):
    if [counts[k]["count"] for k in ("zeta_parent", "derivative_parent", "zeta_upper_half")] != [2, 0, 1]:
        return {"state": "undecided"}
    exists = mandate["copy"] == 1
    return {"state": "received" if exists else "no_occurrence",
            "order_at_each_zero_of_parent": 1, "requested_copy": "present" if exists else "absent"}


def run(mode, mandate):
    validate(mandate)
    key = {"request": {"high_copy_by_derivative": mandate}}
    if mode == "check":
        counts = reference_counts(mandate)
        return {**key, "independent_arb_check": counts, **verdict(mandate, counts)}
    proof = prime_counts(mandate)
    decision = verdict(mandate, proof["counts_from_primes"])
    if mode == "emit":
        return {**key, **proof, **decision}
    counts = reference_counts(mandate, square_control=True)
    if proof["moments_at_four_subdivisions"]["state"] != "undecided":
        raise ArithmeticError("the test expects an initially undecided discriminant")
    if decision["state"] == "undecided" or verdict(mandate, counts) != decision or counts["derivative_of_zeta_squared_upper_half"]["count"] != 1:
        raise ArithmeticError("counter-test of the derivative not verified")
    return {"verification_rectangle": mandate, **proof, "order_at_each_zero_of_parent": 1,
            "requested_copy": decision["requested_copy"],
            "independent_arb_check": {"derivative_zeta_parent": counts["derivative_parent"],
                                      "derivative_of_zeta_squared_upper_half": counts["derivative_of_zeta_squared_upper_half"],
                                      "order_of_zeta_squared_at_requested_point": 2}}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--emit", type=json.loads, metavar="MANDATE_JSON")
    mode.add_argument("--check", type=json.loads, metavar="MANDATE_JSON")
    args = parser.parse_args()
    if args.emit is not None:
        receipt = run("emit", args.emit)
    elif args.check is not None:
        receipt = run("check", args.check)
    else:
        receipt = run("summary", {**CELL, "copy": 2})
    print(json.dumps(receipt, ensure_ascii=True, indent=2))
