"""Search for the disks in the parent, or alternate the checks of the same disk."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from flint import acb, arb, ctx
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from lens import lens_count
from absolute_zero import receive
from zero_by_counts import analytic
from verify import EulerMaclaurin, PANELS, certify_disk

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import chord_signs, prime_jet, prime_tail, rational
from cell_moments_by_euler import contour


def explore(rank, *, blessing=False, two_lenses=False):
    ctx.prec = 128
    parent = analytic(rank, 16384, 16, 24, stop_pair=True)
    key = "lens_blessing_zero_number" if blessing else "parent_lenses_zero_number"
    if two_lenses:
        key = "two_stable_lenses_zero_number"
    act = dict(request={key:rank}, parent=parent, attempts=[], state="undecided")
    if parent["state"] != "pair":
        return act
    lo, hi = map(Fraction, parent["last_band"]["band"])
    em = EulerMaclaurin()
    fixed = []
    for cells in (2, 4, 8, 16, 32):
        r = (hi-lo)/(2*cells)
        for j in range(cells):
            h = lo+(2*j+1)*r
            for offset in (r/4, r):
                if blessing or two_lenses:
                    # The intersection is mirror-stable. Its horizontal extent from
                    # the critical line is r-offset. Both vertical tips lie in this band.
                    if offset == r or r-offset > Fraction(3,4):
                        continue
                    x = Fraction(1,2)+offset
                    lens = lens_count(em.value,x,h,r)
                    act["attempts"].append(dict(sigma=str(x),mirror_sigma=str(1-x),
                                                height=str(h),radius=str(r),lens=lens))
                    if lens["count"] == 1:
                        if two_lenses:
                            index = len(act["attempts"])-1
                            for old_h,old_r,old_index in fixed:
                                if abs(old_h-h) >= old_r+r:
                                    ordered = sorted([(old_h,old_index),(h,index)])
                                    act.update(state="two_fixed_ordered",
                                               disks_low_high=[i for _,i in ordered],
                                               disk_of_zero_number=ordered[parent["local_zero_number"]-1][1],
                                               order_of_requested_point=1,second_copy_at_point="absent")
                                    return act
                            fixed.append((h,r,index))
                            continue
                        act.update(state="rank_blessed", witness=len(act["attempts"])-1,
                                   local_zero_number=parent["local_zero_number"], order_of_requested_point=1,
                                   second_copy_at_point="absent")
                        return act
                    continue
                if offset+r > Fraction(3,4):
                    continue
                x = Fraction(1,2)+offset
                row = dict(sigma=str(x), mirror_sigma=str(1-x), height=str(h), radius=str(r),
                           disk=certify_disk(em,x,h,r))
                act["attempts"].append(row)
                if row["disk"]["count"] != 1:
                    continue
                row["lens"] = lens_count(em.value,x,h,r)
                lens = row["lens"]["count"]
                if lens == 0:
                    act.update(state="orbit_two", witness=len(act["attempts"])-1,
                               designation="orbit of the two indices, without left-right attribution")
                    return act
                if lens == 1:
                    for old_h, old_r, old_index in fixed:
                        if abs(old_h-h) >= old_r+r:
                            ordered = sorted([(old_h,old_index),(h,len(act["attempts"])-1)])
                            act.update(state="two_fixed_ordered",
                                       disks_low_high=[idx for _,idx in ordered],
                                       disk_of_zero_number=ordered[parent["local_zero_number"]-1][1])
                            return act
                    fixed.append((h,r,len(act["attempts"])-1))
    return act


def alternate(rank):
    ctx.prec = 128
    ordinal = receive(rank,16384)
    act = dict(request={"methods_zero_number":rank}, ordinal=ordinal, attempts=[], state="undecided")
    if ordinal["state"] != "received":
        return act
    x,h,r = (Fraction(ordinal["disk"][k]) for k in ("sigma","height","radius"))
    em = EulerMaclaurin()
    poly = None
    for level, panels in enumerate(PANELS):
        ctx.prec = 128
        disk = certify_disk(em,x,h,r,(panels,))
        act["attempts"].append(dict(method="rouche",panels=panels,disk=disk))
        if disk["count"] == 1:
            act.update(state="singleton_replayed", winner="rouche")
            return act
        if disk["count"] == 0:
            raise ArithmeticError("zero count incompatible with the ordinal designation")
        degree, cutoff = 120, 200000
        ctx.prec, ctx.cap = 384, degree+1
        c = acb(rational(x),rational(h))
        anchor = acb(20,rational(h))
        rr = rational(r)
        if not abs(c-anchor-acb(rr,rr))+arb(1)/4 < 32:
            continue
        if poly is None:
            poly,powers,psi = prime_jet(anchor,cutoff,degree)
            tail = prime_tail(cutoff,psi)
            act["jet"] = dict(degree=degree,prime_cutoff=cutoff,prime_powers=powers,bits=ctx.prec)
        sub = 2**level
        p = contour(poly,anchor,c,rr,rr,tail,degree,sub)
        n = None if p is None else p[0].real.unique_fmpz()
        signs = chord_signs(poly,anchor,x,h,r,tail,degree)
        act["attempts"].append(dict(method="square_chord",subdivisions=sub,
                                     count=None if n is None else int(n),signs=signs))
        if n == 1 and len(signs) == 2 and signs[0]*signs[1] == -1:
            act.update(state="singleton_replayed",winner="square_chord")
            return act
    return act


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["parent","methods","blessing","two-lenses"])
    parser.add_argument("rank",type=int)
    args = parser.parse_args()
    result = alternate(args.rank) if args.mode == "methods" else explore(
        args.rank, blessing=args.mode == "blessing", two_lenses=args.mode == "two-lenses")
    print(json.dumps(result))
