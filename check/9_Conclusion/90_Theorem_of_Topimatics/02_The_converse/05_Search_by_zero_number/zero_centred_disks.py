"""Open disks of every radius around the exact barycentre of the cell of the zero."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import argparse
from fractions import Fraction
import json

from flint import ctx
from zero_recurrence import produce
from zero_in_band import contour_count
from verify import EulerMaclaurin, N, ORDER


def rule(rank, count, budget=16384, depth=24):
    source = produce(rank, count, budget=budget, depth=depth)
    cell = source["designation"]
    act = dict(request={"centred_disks_rank": rank}, counts=source, state="undecided")
    if cell["state"] not in ("received", "pair"):
        return act
    act["centre"] = dict(band=cell["last_band"]["band"], definition="first physical moment / count")
    if cell["state"] == "received":
        act.update(state="every_radius", witness={"zero_number": rank, "distance_to_centre": "0"},
                   rule="for every r>0 take this same occurrence again")
        return act
    if source["state"] != "identity_refuted":
        return act
    lo, hi = map(Fraction, act["centre"]["band"])
    cut = Fraction(source["sub_contours"][-1]["band"][1])
    # For the two physical positions a,b, both distances to m are |a-b|/2.
    act.update(state="empty_radius", symbolic_radius_of_block="dist(a,b)/2", attempts=[])
    # Bracket the cut by a zero-free strip. Its half-width bounds both
    # distances from below. This starting radius also keeps the disk in
    # the parent's height interval by the barycentre relation.
    radius = min(cut-lo, hi-cut)/2
    for _ in range(depth):
        low, high = cut-radius, cut+radius
        attempt = {"band": [str(low), str(high)], "radius": str(radius)}
        act["attempts"].append(attempt)
        try:
            number, nodes = count(low, high, budget)
        except (ArithmeticError, RecursionError) as exc:
            attempt["failure"] = str(exc)
        else:
            attempt.update(count=number, nodes=nodes)
            if number == 0:
                act["empty_rational_radius_on_zeta"] = str(radius)
                break
        radius /= 2
    return act


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    rank = parser.parse_args().rank
    ctx.prec = 128
    em = EulerMaclaurin()
    def count(a, b, limit, regularize=False):
        return contour_count(em, a, b, limit, regularize=regularize)
    receipt = rule(rank, count)
    receipt.update(bits=ctx.prec, evaluator="Euler-Maclaurin, prime logarithms", N=N, order=ORDER)
    print(json.dumps(receipt))
