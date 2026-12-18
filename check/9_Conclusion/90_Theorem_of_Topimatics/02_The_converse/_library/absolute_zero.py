"""Receive only an ordinal among positive-height zeta zeros and produce its disk from primes."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import argparse
from fractions import Fraction
import json

from flint import ctx

from zero_in_band import contour_count, produce
from verify import EulerMaclaurin


def receive(rank, budget):
    if rank < 1 or budget < 1:
        raise ValueError("positive zero number and node budget required")
    report = {"requested_zero_number": rank, "budget_per_step": budget, "slices": []}
    low = Fraction(1)
    # (s-1) zeta(s) is holomorphic across the pole and equals one at s=1.
    # A zero count of zero here proves that no positive-height prefix was skipped.
    try:
        count, nodes = contour_count(EulerMaclaurin(), -low, low, budget, regularize=True)
    except (ArithmeticError, RecursionError) as exc:
        return {**report, "state": "undecided", "reason": str(exc)}
    report["origin"] = {"band": ["-1","1"], "regularised_count": count, "contour_nodes": nodes}
    if count:
        return {**report, "state": "undecided", "reason": "non-empty origin"}
    prefix = 0
    while True:
        high = 2*low
        step = produce(low, high, rank-prefix, budget)
        report["slices"].append(step)
        if step["state"] == "received":
            return {**report, "state": "received", "occurrences_before_slice": prefix,
                    "disk": step["disk"]}
        if step["state"] == "undecided":
            return {**report, "state": "undecided", "reason": step["reason"]}
        prefix += step["count"]
        low = high


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    parser.add_argument("--budget", type=int, default=16384)
    args = parser.parse_args()
    ctx.prec = 128
    print(json.dumps(receive(args.rank,args.budget), ensure_ascii=True, indent=2))
