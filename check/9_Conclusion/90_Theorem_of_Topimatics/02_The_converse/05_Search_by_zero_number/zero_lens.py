"""Tie an off-centre disk and its lens to the zero in a cell of count two."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import argparse
from fractions import Fraction
import json

from flint import acb, arb, ctx
from lens import lens_count, winding
from absolute_zero import receive
from zero_recurrence import arithmetic_receipt
from verify import EulerMaclaurin, certify_disk, rational


def shifted_product(shift):
    """Control on the archived translated product, counted on actual circles."""
    b = Fraction(shift)
    if not 0 < b <= Fraction(1, 32):
        raise ValueError("shift outside the cell of the control")
    ctx.prec = 128
    em = EulerMaclaurin()
    def value(s):
        return em.value(s+rational(b))*em.value(s-rational(b))
    h, radius = Fraction(113,8), Fraction(3,32)
    r = b/2
    def disk(x, rad):
        c = acb(rational(x), rational(h))
        return winding(value,[lambda t: c+rational(rad)*acb(0,2*arb.pi()*t).exp()])
    axis = Fraction(1,2)
    parent = disk(axis,radius)
    left, right = disk(axis-b,r), disk(axis+b,r)
    lens = lens_count(value, axis-b, h, r)
    complete = (b+r <= radius and parent["count"] == 2 and
                left["count"] == right["count"] == 1 and lens["count"] == 0)
    return dict(request={"lens_shift":shift}, function="zeta(s+b)*zeta(s-b)",
                height=str(h), parent_radius=str(radius), disk_radius=str(r),
                left_sigma=str(axis-b), right_sigma=str(axis+b),
                parent=parent, left=left, right=right, lens=lens,
                state="orbit_two" if complete else "undecided")


def run(rank):
    ctx.prec = 128
    counts = arithmetic_receipt(rank)
    act = dict(request={"lens_rank": rank}, parent=counts, attempts=[], state="undecided")
    if counts["state"] != "identity_refuted":
        return act
    parent = counts["designation"]
    lo, hi = map(Fraction, parent["last_band"]["band"])
    cut = Fraction(counts["sub_contours"][-1]["band"][1])
    band = (lo, cut) if parent["local_zero_number"] == 1 else (cut, hi)
    ordinal = receive(rank, parent["limits"]["nodes_per_contour"])
    act["localisation"] = ordinal
    if ordinal["state"] != "received":
        return act
    h, r = (Fraction(ordinal["disk"][k]) for k in ("height", "radius"))
    if not band[0] <= h-r < h+r <= band[1]:
        return act
    em = EulerMaclaurin()
    for offset in (r/4, r/8, Fraction(0)):
        x = Fraction(1, 2)+offset
        # Same horizontal bounds as the ordinal contours. Reflection
        # preserves height. The unique zero in this subband has the named zero number.
        if x+r > Fraction(5,4) or 1-x-r < Fraction(-1,4):
            continue
        row = dict(sigma=str(x), mirror_sigma=str(1-x), height=str(h), radius=str(r),
                   sub_band=list(map(str,band)), disk=certify_disk(em, x, h, r))
        act["attempts"].append(row)
        if row["disk"]["count"] != 1:
            continue
        row["lens"] = lens_count(em.value, x, h, r)
        number = row["lens"]["count"]
        if number is None:
            continue
        if number != 1:
            raise ArithmeticError("lens incompatible with the singleton of the stable sub-band")
        act.update(state="singleton_orbit", mirror_companion=rank,
                   other_rank_of_parent=rank+1 if parent["local_zero_number"] == 1 else rank-1)
        break
    return act


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request")
    parser.add_argument("--product", action="store_true")
    args = parser.parse_args()
    print(json.dumps(shifted_product(args.request) if args.product else run(int(args.request))))
