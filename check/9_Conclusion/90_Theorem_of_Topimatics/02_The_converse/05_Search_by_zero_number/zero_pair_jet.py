"""From the absolute zero number to ζ'(z) and ζ(m) in the first slice met with count two."""
import argparse
import json
import sys
from fractions import Fraction
from pathlib import Path

from flint import acb, arb, ctx
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from zero_by_counts import analytic

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail, rational
from jet_and_recurrence_count_two import bounds, jet_at_offset
from cell_moments_by_euler import contour


def height_verdict(delta, local_rank):
    if delta <= 0:
        return "equal_height"
    if delta > 0:
        return "lower_height" if local_rank == 1 else "upper_height"
    return "undecided"


def run(rank, height_only=False):
    ctx.prec = 128
    designation = analytic(rank, 16384, 16, 24, stop_pair=True)
    question = "pair_height_rank" if height_only else "pair_jet_zero_number"
    result = dict(request={question:rank}, designation=designation, state="undecided", attempts=[])
    if designation["state"] != "pair":
        return result
    lo, hi = map(Fraction, designation["last_band"]["band"])
    degree, limit = 120, 200000
    ctx.prec, ctx.cap = 384, degree+1
    h = rational(str((hi+lo)/2))
    anchor, c = acb(20,h), acb(arb(1)/2,h)
    if height_only:
        result.update(centre="exact barycentre of the designated pair", origin=str((hi+lo)/2))
        if not abs(c-anchor+acb(-arb(1)/2,rational((hi-lo)/2)))+arb(1)/4 < 32:
            result["reason"] = "cell outside the disk of the jet"
            return result
    poly, powers, psi = prime_jet(anchor, limit, degree)
    tail = prime_tail(limit, psi)
    result.update(degree=degree, cutoff=limit, bits=ctx.prec, prime_powers=powers)
    for sub in (1,2,4,8,16,32,64,128,256):
        p = contour(poly, anchor, c, arb(1)/2, rational(str((hi-lo)/2)), tail, degree, sub)
        if p is None or p[0].real.unique_fmpz() != 2:
            continue
        if not all(v.imag.contains(0) for v in p):
            raise ArithmeticError("contour symmetry")
        mid = p[1].real/2
        delta = 2*p[2].real-p[1].real**2
        if height_only:
            state = height_verdict(delta, designation["local_zero_number"])
            row = dict(subdivisions=sub, count=2, delta=bounds(delta), height_m=bounds(h+mid))
            if delta > 0:
                sign = -1 if designation["local_zero_number"] == 1 else 1
                row["named_height_minus_height_m"] = str(sign*delta.sqrt()/2)
            elif state == "equal_height":
                row["named_height_minus_height_m"] = "0"
            result["attempts"].append(row)
            result["state"] = state
            if state != "undecided":
                break
            continue
        value,_ = jet_at_offset(poly, anchor,c,mid,tail,degree)
        row = dict(subdivisions=sub, delta=bounds(delta), midpoint=bounds(h+mid),
                   zeta_m=[bounds(value.real),bounds(value.imag)])
        result["attempts"].append(row)
        if delta > 0:
            # Mirror stability and positive discriminant give two distinct real
            # ordinates; the sign in Newton's formula is fixed by the local zero number.
            sign = -1 if designation["local_zero_number"] == 1 else 1
            point = mid + sign*delta.sqrt()/2
            _,derivative = jet_at_offset(poly,anchor,c,point,tail,degree)
            row.update(height_z=bounds(h+point),derivative_z=[bounds(derivative.real),bounds(derivative.imag)])
            if not value.contains(0) and not derivative.contains(0):
                result["state"] = "two_simple_derivative_and_value_nonzero"
                break
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--height", action="store_true")
    args = parser.parse_args()
    data = json.dumps(run(args.rank, args.height), indent=2, ensure_ascii=True)
    if args.output:
        args.output.write_text(data+"\n",encoding="utf8")
    else:
        print(data)
