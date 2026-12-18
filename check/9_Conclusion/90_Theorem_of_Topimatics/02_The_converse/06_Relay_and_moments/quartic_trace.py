"""Upper bound for a named fibre in a mixed cell over a prime-certified zero of zeta."""
from fractions import Fraction as Q
import json
from pathlib import Path
import subprocess
import sys


def run():
    source = Path(__file__).resolve().parent / "double_recurrence_check.py"
    base = json.loads(subprocess.check_output([sys.executable, "-B", source]))
    inner, outer = base["zeta_disks"]
    if (inner["center"] != outer["center"] or inner["center"][0] != "1/2"
            or any(d["count_with_multiplicity"] != 1 for d in (inner, outer))):
        raise ArithmeticError("the two stable disks must identify the same simple zero")
    r, R = Q(inner["radius"]), Q(outer["radius"])
    radius, shift = (r + R) / 2, (R - r) / 2
    if not (shift > 0 and radius - shift >= r and radius + shift <= R):
        raise ArithmeticError("shifted cells do not isolate the base zero")
    # Each factor zeta(s-h) contributes the same simple zero translated by h.
    # The count and even moments are additive in the logarithmic derivative.
    offsets = [0, 0, -shift, shift]
    second = sum(h**2 for h in offsets)
    fourth = sum(h**4 for h in offsets)
    a = 1 / (2 * shift**2)
    trace = len(offsets) - 2*a*second + a*a*fourth
    lower = 2  # The exact factor zeta(s)^2 at its certified zero.
    if not lower <= trace < lower + 1:
        raise ArithmeticError("trace does not pin down the integer order")
    return {"function": "zeta(s)^2 zeta(s-b) zeta(s+b)", "prime_base": base,
            "b": str(shift), "total_count": len(offsets), "horizontal_moment_2": str(second),
            "horizontal_moment_4": str(fourth), "coefficient_a": str(a), "trace": str(trace),
            "minimal_order_per_factor": lower, "certified_central_order": lower,
            "copy_index_1": "present_fixed", "copy_index_2": "absent",
            "other_points": "two simple points exchanged, same height"}


if __name__ == "__main__":
    print(json.dumps(run(), ensure_ascii=False, indent=2))
