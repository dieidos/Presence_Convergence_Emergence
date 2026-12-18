"""Certify the order of the recurrence of a pair from its integer counts."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import argparse
from fractions import Fraction
import json

from flint import ctx
from zero_by_counts import receive
from zero_in_band import contour_count
from verify import EulerMaclaurin, N, ORDER


def arithmetic_receipt(rank):
    ctx.prec = 128
    em = EulerMaclaurin()
    def count(a, b, limit, regularize=False):
        return contour_count(em, a, b, limit, regularize=regularize)
    result = produce(rank, count)
    result.update(evaluator="Euler-Maclaurin and prime logarithms", bits=ctx.prec, N=N, order=ORDER)
    return result


def produce(rank, count, budget=16384, bands=16, depth=24):
    designation = receive(rank, count, budget=budget, bands=bands, depth=depth, stop_pair=True)
    receipt = dict(request={"recurrence_rank": rank}, designation=designation,
                   state="undecided", sub_contours=[])
    if designation["state"] != "pair":
        return receipt
    # Coordinates relative to the SAME origin throughout, including after a cut.
    lo, hi = map(Fraction, designation["last_band"]["band"])
    receipt.update(origin_height=str((lo+hi)/2), parent_count=2,
                   recurrence="2*p[n+2]=2*p[1]*p[n+1]-(p[1]^2-p[2])*p[n]",
                   constant_trace_of_2X_minus_p1=0)
    for _ in range(depth):
        for ratio in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3)):
            cut = lo + ratio*(hi-lo)
            attempt = dict(band=[str(lo), str(cut)])
            receipt["sub_contours"].append(attempt)
            try:
                left, nodes = count(lo, cut, budget)
            except (ArithmeticError, RecursionError) as exc:
                attempt["failure"] = str(exc)
                continue
            attempt.update(count=left, nodes=nodes)
            if left not in (0, 1, 2):
                raise ArithmeticError("sub-count incompatible with the pair")
            if left == 1:
                receipt.update(state="identity_refuted", minimal_order=2,
                               reason="singleton_strictly_separated_in_height",
                               requested_position="low" if designation["local_zero_number"] == 1 else "high")
                return receipt
            # Retain both occurrences. No cut can prove equality by exhaustion.
            if left == 0:
                lo = cut
            else:
                hi = cut
            break
        else:
            return receipt
    return receipt


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    args = parser.parse_args()
    print(json.dumps(arithmetic_receipt(args.rank)))
