"""Two chords of the same zero, proposed from counts and from moduli without sign."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import argparse
from fractions import Fraction
import json

from flint import ctx
from zero_in_band import contour_count
from zero_by_counts import analytic
from chord_stage import endpoint_reserves, plan_for
from verify import EulerMaclaurin


def candidates(rank):
    ctx.prec = 128
    ordinal = analytic(rank, 16384, 16, 24)
    report = {"request": {"palindrome_chord_rank": rank}, "ordinal": ordinal,
              "state": "undecided", "subdivisions": []}
    if ordinal["state"] != "received":
        return {**report, "reason": ordinal["reason"]}
    a, b = map(Fraction, ordinal["last_band"]["band"])
    u, v = a, b
    em = EulerMaclaurin()
    limits = ordinal["limits"]
    for _ in range(limits["subdivisions"]):
        cut = (u + v) / 2
        try:
            count, nodes = contour_count(em, u, cut, limits["nodes_per_contour"])
        except (ArithmeticError, RecursionError) as exc:
            return {**report, "reason": str(exc)}
        report["subdivisions"].append({"band": [str(u), str(cut)],
                                        "count": count, "nodes": nodes})
        if count == 1:
            v = cut
        elif count == 0:
            u = cut
        else:
            raise ArithmeticError("sub-count incompatible with the singleton")
        if a < u and v < b:
            break
    else:
        return {**report, "reason": "no strictly inner sub-band isolated"}

    # The unique zero lies in (u,v). Both competing chords enclose it and
    # stay inside (a,b), whose total count was certified without line signs.
    report["inner_band"] = [str(u), str(v)]
    receipt = endpoint_reserves((a+b)/2, (a, v, u, b))
    if receipt is None:
        return {**report, "reason": "the prime jet does not separate every modulus from zero"}
    rows, jet = receipt
    return {**report, "state": "candidates", "jet": jet,
            "chords": [plan_for(rows[:2]), plan_for(rows[2:])]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    args = parser.parse_args()
    print(json.dumps(candidates(args.rank), ensure_ascii=True))
