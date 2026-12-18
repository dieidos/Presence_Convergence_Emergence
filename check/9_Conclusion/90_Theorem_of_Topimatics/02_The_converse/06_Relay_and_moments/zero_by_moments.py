"""Receive a local zero number in a prescribed mirror-stable rectangle using prime-side moments."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
import argparse
import json
from fractions import Fraction
from pathlib import Path
import subprocess
import sys

from flint import acb, arb, ctx

from verify import EulerMaclaurin, rational


CELL = ("14", "22", "1/8")
PRODUCER = Path(__file__).resolve().parent.parent / "_library" / "cell_moments_by_euler.py"


def endpoint_sign(em, height):
    s = acb(rational("1/2"), rational(height))
    xi = s*(s-1)/2 * (s/2).gamma() * (-s*arb.pi().log()/2).exp() * em.value(s)
    if not xi.imag.contains(0):
        raise ArithmeticError("completed zeta misses its real axis")
    return 1 if xi.real > 0 else -1 if xi.real < 0 else None


def enclosure(pair):
    return arb(pair[0]).union(arb(pair[1]))


def receive(rank, cell=CELL):
    # The prover receives the rectangle, without a zero height, partition or expected sign.
    if rank < 1:
        raise ValueError("the zero number starts at one")
    bottom, top, width = map(Fraction, cell)
    if not (0 < bottom < top and 0 < width <= Fraction(1, 2)):
        raise ValueError("require 0 < bottom < top and 0 < half-width <= 1/2")
    request = {"rectangle": list(cell), "local_zero_number": rank}
    em = EulerMaclaurin()
    signs = [endpoint_sign(em, h) for h in cell[:2]]
    result = {"request": request, "xi_signs_at_endpoints": signs}
    run = subprocess.run([sys.executable, "-B", str(PRODUCER), *cell], capture_output=True)
    if run.returncode:
        diagnostic = run.stderr.decode(errors="replace").strip()
        if diagnostic.endswith("ValueError: Outside Taylor cover"):
            return {**result, "state": "undecided", "reason": "cell outside the prover's Taylor disk"}
        raise RuntimeError(diagnostic)
    data = json.loads(run.stdout)
    if data["rectangle"] != request["rectangle"]:
        raise ArithmeticError("moment receipt belongs to another cell")
    attempt = next((a for a in reversed(data["attempts"]) if "count" in a), {})
    count = attempt.get("count")
    result["count"] = count
    if count is None:
        return {**result, "state": "undecided"}
    if None not in signs:
        result["remainder_on_endpoint_partition"] = count - int(signs[0] != signs[1])
    if "discriminant" in attempt:
        result["discriminant"] = attempt["discriminant"]
    if rank > count:
        return {**result, "state": "rank_absent"}
    if count == 1:
        return {**result, "state": "received", "root_order": 1,
                "requested_height": list(cell[:2])}
    if count != 2 or "discriminant" not in attempt:
        return {**result, "state": "undecided"}
    # Both roots are real for Delta >= 0. Coincidence requires exact equality.
    delta = enclosure(attempt["discriminant"])
    if delta < 0:
        return {**result, "state": "exchanged_pair"}
    if not delta >= 0:
        return {**result, "state": "undecided"}
    p1 = enclosure(attempt["moments"][1])
    centre = (rational(cell[0]) + rational(cell[1]))/2
    root = delta.sqrt()
    heights = [centre+(p1-root)/2, centre+(p1+root)/2]
    lower = heights[rank-1].lower().max(rational(cell[0]))
    upper = heights[rank-1].upper().min(rational(cell[1]))
    answer = {**result, "state": "received",
              "separated_intervals": heights[0] < heights[1],
              "requested_height": [lower.str(14), upper.str(14)]}
    if delta > 0:
        answer["root_order"] = 1
    elif delta.is_zero():
        answer["root_order"] = 2
        answer["copy_number"] = rank
    return answer


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank", type=int)
    parser.add_argument("--cell", nargs=3, metavar=("BOTTOM", "TOP", "HALF_WIDTH"),
                        default=CELL, help="Rational rectangle centred on the critical line")
    args = parser.parse_args()
    if args.rank < 1:
        parser.error("the zero number starts at one")
    ctx.prec = 128
    print(json.dumps(receive(args.rank, args.cell), ensure_ascii=True, indent=2))
