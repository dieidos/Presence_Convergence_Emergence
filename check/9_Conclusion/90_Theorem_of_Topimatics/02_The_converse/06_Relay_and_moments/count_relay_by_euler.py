"""Derive a prescribed upper cell count from two previous verified counts."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse

import argparse
from fractions import Fraction
import json
from pathlib import Path
import subprocess
import sys


def count(cell):
    command = [sys.executable, str(Path(__file__).resolve().parent.parent / "_library" / "cell_moments_by_euler.py"),
               *cell, "--count-only"]
    proof = json.loads(subprocess.check_output(command))
    return proof, dict(cell=proof["rectangle"], count=proof["attempts"][-1].get("count"))


def receive(whole, lower, requested):
    # Each input count is a verified contour count, including a zero-free boundary.
    a,b,w = map(Fraction,whole["cell"])
    left,cut,lower_w = map(Fraction,lower["cell"])
    lo,hi,target_w = map(Fraction,requested)
    if not (a == left < cut == lo < hi == b and lower_w == w == target_w):
        raise ValueError("The receipts do not partition the requested rectangle")
    total,part = whole["count"],lower["count"]
    if total is None or part is None:
        return dict(count=None,verdict="undecided")
    if not (type(total) is int and type(part) is int and 0 <= part <= total):
        raise ValueError("Inconsistent certified counts")
    result = total-part
    return dict(count=result, verdict="fixed" if result == 1 else
                "empty" if result == 0 else "unresolved_occurrence")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for field in ("bottom","cut","top","half_width"):
        parser.add_argument(field)
    parser.add_argument("--moment", action="store_true", help="Transmit the remaining singleton by its first moment")
    args = parser.parse_args()
    whole = [args.bottom,args.top,args.half_width]
    lower = [args.bottom,args.cut,args.half_width]
    requested = [args.cut,args.top,args.half_width]
    parent_proof,parent_act = count(whole)
    lower_proof,lower_act = count(lower)
    derived = receive(parent_act,lower_act,requested)
    # A fresh process now measures the prescribed cell without either previous count.
    direct_proof,direct_act = count(requested)
    agreement = derived["count"] is not None and derived["count"] == direct_act["count"]
    if direct_act["count"] is not None and derived["count"] is not None and not agreement:
        raise ArithmeticError("Independent contour count disagrees")
    if args.moment and parent_act["count"] == 2 and lower_act["count"] == 1:
        from flint import arb
        from certify_cell_by_euler import rational

        def height_sum(proof):
            low, high, _ = proof["rectangle"]
            center = rational(str((Fraction(low) + Fraction(high)) / 2))
            row = proof["attempts"][-1]
            left, right = row["moments"][1]
            return row["count"] * center + arb(left).union(arb(right))

        remaining = height_sum(parent_proof) - height_sum(lower_proof)
        derived.update(point="2*m_parent-m_lower", zeta_at_point="zero_exact",
                       height_enclosure=remaining.str(15))
        if agreement:
            measured = height_sum(direct_proof)
            if not remaining.overlaps(measured):
                raise ArithmeticError("Disjoint enclosures of the remaining first moment")
            direct_act.update(height_enclosure=measured.str(15), overlaps_transfer=True)
    print(json.dumps(dict(request=requested, acts=[parent_act,lower_act], derived=derived,
                          direct=direct_act, verified_agreement=agreement,
                          contours=[parent_proof,lower_proof,direct_proof]),indent=2))


if __name__ == "__main__":
    main()
