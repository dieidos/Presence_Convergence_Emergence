"""From a zero number, produce the block and the single neighbouring witness handed to the verifier."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import argparse
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from flint import ctx

from zero_by_counts import analytic
from zero_in_band import contour_count
from verify import EulerMaclaurin
from horizontal_count_by_euler import run as euler_count


def save(path, value):
    raw = (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")
    path.write_bytes(raw)
    return {"file": path.name, "sha256": hashlib.sha256(raw).hexdigest()}


def neighbour(cell, rank, em, budget):
    low, high = map(Fraction, cell["band"])
    lower_rank, upper_rank = cell["N_low"] + 1, cell["N_high"]
    if upper_rank - lower_rank != 1 or rank not in (lower_rank, upper_rank):
        raise ArithmeticError("The cell must contain two zeros, one of them the requested zero")
    upper_witness = rank == lower_rank
    traces = []
    for _ in range(24):
        for ratio in (Fraction(1, 2), Fraction(1, 3), Fraction(2, 3)):
            cut = low + ratio * (high - low)
            a, b = (cut, high) if upper_witness else (low, cut)
            attempt = {"heights": [str(a), str(b)]}
            traces.append(attempt)
            try:
                count, nodes = contour_count(em, a, b, budget)
            except (ArithmeticError, RecursionError) as exc:
                attempt["failure"] = str(exc)
                continue
            attempt.update(count=count, nodes=nodes)
            break
        else:
            raise ArithmeticError("No regular boundary within the planned budget")
        if count == 1:
            return {"zero_number": upper_rank if upper_witness else lower_rank, "copy_index": 0,
                    "heights": [str(a), str(b)], "count": 1, "fixed": True}, traces
        if count == 0:
            low, high = (low, cut) if upper_witness else (cut, high)
        elif count == 2:
            low, high = a, b
        else:
            raise ArithmeticError("The sub-contour contradicts the parent's count")
    raise ArithmeticError("Separation budget exhausted")


def run(rank, directory):
    directory.mkdir(parents=True, exist_ok=True)
    prefix = directory / f"zero_{rank}"
    path = lambda tail: prefix.with_name(f"{prefix.name}_{tail}.json")
    budget, bands, depth = 16384, 16, 24
    ctx.prec = 128
    pair = analytic(rank, budget, bands, depth, stop_pair=True)
    if pair["state"] != "pair":
        raise ArithmeticError("Designation by the zero number alone does not go through a block of two")
    cell = pair["last_band"]
    count = cell["N_high"] - cell["N_low"]
    block = {"heights": cell["band"], "abscissae": ["-1/4", "5/4"], "N_low": cell["N_low"],
             "N_high": cell["N_high"], "count": count,
             "zero_numbers": list(range(cell["N_low"] + 1, cell["N_high"] + 1)), "stable": True}
    witness, attempts = neighbour(cell, rank, EulerMaclaurin(), budget)
    sources = {"from_origin_to_block": save(path("origin_block"), pair),
               "neighbour_contours": save(path("neighbour_search"), attempts)}
    heights = sorted(set(map(Fraction, block["heights"] + witness["heights"])))
    strict = euler_count(heights)
    n = {Fraction(c["T"]): c["N"] for c in strict["counts"]}
    low, high = map(Fraction, block["heights"])
    wl, wh = map(Fraction, witness["heights"])
    if (n[low], n[high], n[wl], n[wh]) != (cell["N_low"], cell["N_high"],
                                             witness["zero_number"] - 1, witness["zero_number"]):
        raise ArithmeticError("Disagreement of the absolute counts from the Euler product")
    sources["check_by_euler_product"] = save(path("euler_jet"), strict)
    packet = {"requested_zero_number": rank, "copy_index": 0, "copy_convention": "Lean base 0",
              "block": block, "witnesses": [witness], "sources": sources}
    packet_ref = save(path("relay_input"), packet)

    # The verifier's payload above is complete before this independent direct isolation.
    remaining = set(block["zero_numbers"]) - {witness["zero_number"]}
    if remaining != {rank} or block["count"] - witness["count"] != 1:
        raise ArithmeticError("The requested zero is not the remaining singleton")
    ctx.prec = 128
    direct = analytic(rank, budget, bands, depth)
    if direct["state"] != "received" or direct["last_band"]["N_low"] != rank - 1 or \
            direct["last_band"]["N_high"] != rank:
        raise ArithmeticError("The direct check from the origin failed")
    direct_ref = save(path("origin"), direct)
    report = {**packet, "remainder": {"zero_number": rank, "copy_index": 0, "count": 1, "fixed": True},
              "copy_1_check": {"state": "absent", "order": 1},
              "sole_transmitted_input": packet_ref,
              "direct_check_after_production": {**direct_ref, "disk": direct["disk"]}}
    save(path("transmission"), report)
    print(json.dumps(report, ensure_ascii=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    run(args.rank, args.output)
