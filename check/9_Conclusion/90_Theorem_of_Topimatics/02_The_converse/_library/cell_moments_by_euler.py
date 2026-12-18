"""Certify contour moments on a prescribed mirror-stable rectangle from prime powers."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I

import argparse
import json
from fractions import Fraction

from flint import acb, acb_poly, arb, ctx

from certify_cell_by_euler import prime_jet, prime_tail, rational, truncation_errors


def contour(poly, anchor, center, half_width, half_height, tail, degree, subdivisions, *, record_panel=None):
    corners = [acb(x*half_width, y*half_height)
               for x,y in [(-1,-1),(1,-1),(1,1),(-1,1)]]
    length = max(abs(center+z-anchor).upper() for z in corners)
    extra = arb(1)/4
    error = sum(truncation_errors(anchor, length+extra, tail, degree))
    pad = arb(0,error.upper())
    pad_deriv = arb(0,(error/extra).upper())
    one = acb(0,1)
    moments = [acb(0) for _ in range(3)]
    for left, right in zip(corners, corners[1:] + corners[:1]):
        # Recenter the polynomial regularly to control interval dependency.
        blocks = 16
        for k in range(blocks):
            step = (right-left)/blocks
            mid = left + (k+arb(1)/2)*step
            local = poly(acb_poly([center+mid-anchor, 1]))
            deriv = local.derivative()
            dz = step/subdivisions
            half = arb(0,arb(1)/2)
            for j in range(subdivisions):
                t = (j+arb(1)/2+half)/subdivisions-arb(1)/2
                arg = t*step
                f = local(arg) + acb(pad,pad)
                if f.contains(0):
                    return None
                fp = deriv(arg) + acb(pad_deriv,pad_deriv)
                value = dz * fp/f
                if record_panel is not None:
                    record_panel(f, fp, value / (2*arb.pi()*one))
                u = (mid+arg)/one
                for n in range(3):
                    moments[n] += value
                    value *= u
    return [v/(2*arb.pi()*one) for v in moments]


def barycentre_conclusion(count, discriminant):
    if count == 0:
        return "no_occurrence", "zero_count"
    if count == 1:
        return "zero_exact", "first_moment_of_the_singleton"
    if count == 2 and discriminant is not None:
        if discriminant.is_zero():
            return "zero_exact", "discriminant_exactly_zero"
        if not discriminant.contains(0):
            return "nonzero", "strict_discriminant"
    return "undecided", "insufficient_proof"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bottom")
    parser.add_argument("top")
    parser.add_argument("half_width")
    parser.add_argument("--budget", type=int, default=256,
                        help="Maximum subdivisions per contour block")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--count-only", action="store_true",
                        help="Stop on a certified integer count")
    mode.add_argument("--barycentre", action="store_true",
                      help="Decide zeta at the exact barycentre of this rectangle")
    mode.add_argument("--fine-moments", action="store_true",
                      help="Retain the moments at the requested subdivision budget")
    args = parser.parse_args()
    bottom,top,width = map(Fraction,(args.bottom,args.top,args.half_width))
    if not (0 < bottom < top and 0 < width <= Fraction(1,2) and args.budget >= 1):
        parser.error("Require 0 < bottom < top, 0 < half-width <= 1/2 and positive budget")
    degree, limit = 120, 200000
    ctx.prec, ctx.cap = 384, degree+1
    # Construct the rational centers at working precision.
    height = rational(str((bottom+top)/2))
    center, anchor = acb(arb(1)/2,height), acb(20,height)
    poly,n,psi = prime_jet(anchor, limit, degree)
    tail = prime_tail(limit, psi)
    witnessed = []
    state, reason = barycentre_conclusion(None, None)
    sub = 1
    while sub <= args.budget:
        p = contour(poly, anchor, center, rational(str(width)), rational(str((top-bottom)/2)),
                    tail, degree, sub)
        row = dict(subdivisions_per_block=sub)
        if p is not None:
            # Mirror invariance makes all three contour integrals real.
            if not all(v.imag.contains(0) for v in p):
                raise ArithmeticError("Mirror check failed")
            count = p[0].real.unique_fmpz()
            disc = None
            row["moments"] = [[v.real.lower().str(13),v.real.upper().str(13)] for v in p]
            if count is not None:
                row["count"] = int(count)
            if count == 2:
                disc = 2*p[2].real-p[1].real**2
                row["discriminant"] = [disc.lower().str(13),disc.upper().str(13)]
                row["verdict"] = ("both_fixed" if disc > 0 else
                                  "mirror_exchanges" if disc < 0 else "undecided")
            if args.barycentre:
                state, reason = barycentre_conclusion(count, disc)
        witnessed.append(row)
        if args.count_only and "count" in row:
            break
        if args.barycentre and (state != "undecided" or row.get("count", 0) > 2):
            break
        if not args.fine_moments and row.get("verdict") in ("both_fixed","mirror_exchanges"):
            break
        sub *= 2
    rectangle = [args.bottom, args.top, args.half_width]
    proof = dict(rectangle=rectangle, cutoff=limit, degree=degree, bits=ctx.prec,
                 prime_powers=n, log_tail=tail.str(12), psi_at_cutoff=psi.str(12),
                 attempts=witnessed)
    if args.barycentre:
        # The symbolic point uses the exact contour moment. No rounded
        # representative of the point enters the equality certificate.
        proof = dict(request=dict(question="zeta_at_barycentre", rectangle=rectangle),
                     status=state, justification=reason, contour=proof)
    if args.fine_moments:
        state = "certified_moments" if "count" in witnessed[-1] else "undecided"
        proof = dict(request=dict(question="contour_moments", rectangle=rectangle),
                     status=state, contour=proof)
    print(json.dumps(proof, indent=2))


if __name__ == "__main__":
    main()
