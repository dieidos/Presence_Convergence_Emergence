"""Isolate an absolute zero number by contour counts, without any sign reading on the line."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import argparse
from fractions import Fraction
import json
from pathlib import Path

from flint import ctx

from zero_in_band import contour_count
from verify import EulerMaclaurin, N, ORDER


def receive(rank, count, *, budget=16384, bands=16, depth=24, stop_pair=False):
    if min(rank, budget, bands) < 1 or depth < 0:
        raise ValueError("zero number, budget and slices must be positive, depth >= 0")
    report = {"requested_zero_number": rank, "limits": {"nodes_per_contour": budget,
              "slices": bands, "subdivisions": depth}, "contours": []}

    def attempt(a, b, regularize=False):
        record = {"band": [str(a), str(b)], "regularised": regularize}
        report["contours"].append(record)
        try:
            number, nodes = count(a, b, budget, regularize=regularize)
        except (ArithmeticError, RecursionError) as exc:
            record["failure"] = str(exc)
            return None
        record.update(count=number, nodes=nodes)
        return number

    def stop(reason):
        return {**report, "state": "undecided", "reason": reason}

    a = Fraction(1)
    if attempt(-a, a, True) != 0:
        return stop("absence of zeros in the origin band not established")
    na = 0
    for _ in range(bands):
        # In case 2a is itself a zero height, try two other upper boundaries.
        for factor in (Fraction(2), Fraction(7, 4), Fraction(3, 2)):
            b = factor * a
            number = attempt(a, b)
            if number is not None:
                break
        else:
            return stop("no certified upper boundary for the slice")
        nb = na + number
        if rank <= nb:
            break
        a, na = b, nb
    else:
        return stop("slice limit reached before the zero")

    report["target_slice"] = {"band": [str(a), str(b)], "N_low": na, "N_high": nb}
    for level in range(depth + 1):
        report["last_band"] = {"band": [str(a), str(b)], "N_low": na, "N_high": nb}
        if stop_pair and nb - na == 2:
            return {**report, "state": "pair", "local_zero_number": rank-na}
        # Multiplicities are counted; reflection about Re(s)=1/2 fixes a singleton.
        if na == rank - 1 and nb == rank:
            return {**report, "state": "received", "disk": {"sigma": "1/2",
                    "height": str((a+b)/2), "radius": str((b-a)/2)}}
        if level == depth:
            return stop("subdivision limit reached without a singleton")
        for ratio in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3)):
            cut = a + ratio * (b - a)
            left = attempt(a, cut)
            if left is not None:
                break
        else:
            return stop("none of the three inner cuts certified")
        if not 0 <= left <= nb - na:
            raise ArithmeticError("contour counts incompatible with inclusion")
        nc = na + left
        if rank <= nc:
            b, nb = cut, nc
        else:
            a, na = cut, nc


def analytic(rank, budget, bands, depth, *, stop_pair=False):
    em = EulerMaclaurin()
    def count(a, b, limit, regularize=False):
        return contour_count(em, a, b, limit, regularize=regularize)
    return {"evaluator": "Euler–Maclaurin, prime logarithms, Arb contour",
            "precision_bits": ctx.prec, "N": N, "order": ORDER,
            **receive(rank, count, budget=budget, bands=bands, depth=depth, stop_pair=stop_pair)}


def synthetic():
    # Exact rational locations with repetitions; the observer only gets contour counts.
    roots = [(Fraction(1, 4), 3), (Fraction(3, 4), 3), (Fraction(1, 2), 5),
             (Fraction(1, 2), 5), (Fraction(1, 2), 11), (Fraction(1, 2), 12)]
    assert sorted(roots) == sorted((1-x, y) for x, y in roots)
    def count(a, b, limit, regularize=False):
        if any(y in (a, b) for _, y in roots):
            raise ArithmeticError("occurrence on the boundary of the model")
        return sum(a < y < b for _, y in roots), 0
    single = receive(5, count, depth=8)
    multi = receive(3, count, depth=4)
    assert single["state"] == "received" and single["target_slice"]["N_low"] == 4
    center, radius = (Fraction(single["disk"][k]) for k in ("height", "radius"))
    assert [y for _, y in roots if abs(y-center) < radius] == [11]
    assert any("failure" in c for c in single["contours"])
    assert multi["state"] == "undecided" and multi["last_band"]["N_low"] == 2
    assert multi["last_band"]["N_high"] == 4
    return {"evaluator": "synthetic rational multiset, exact counts",
            "occurrences": [[str(x), str(y)] for x, y in roots],
            "rank_after_pair_and_double": single, "rank_in_double_height": multi}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("rank", type=int, nargs="?")
    mode.add_argument("--models", action="store_true")
    parser.add_argument("--budget", type=int, default=16384, help="nodes per contour attempt")
    parser.add_argument("--slices", type=int, default=16)
    parser.add_argument("--depth", type=int, default=24)
    parser.add_argument("--output", type=Path, help="JSON receipt, otherwise standard output")
    args = parser.parse_args()
    ctx.prec = 128
    report = synthetic() if args.models else analytic(args.rank, args.budget, args.slices, args.depth)
    data = json.dumps(report, indent=2, ensure_ascii=False)
    if args.output:
        args.output.write_text(data + "\n", encoding="utf-8")
    else:
        print(data)
