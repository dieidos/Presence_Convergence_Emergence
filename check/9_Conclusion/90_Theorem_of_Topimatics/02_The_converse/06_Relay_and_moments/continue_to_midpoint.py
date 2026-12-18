"""Carry the Euler germ to the barycentre of the archived cell."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse

import json
from fractions import Fraction
from pathlib import Path

from flint import acb, acb_poly, arb, ctx

from certify_cell_by_euler import decide, prime_jet, prime_tail, rational, truncation_errors
from cell_moments_by_euler import contour


def main():
    archive = Path(__file__).resolve().parent / "data" / "euler_cells_receipt.json"
    runs = json.loads(archive.read_text(encoding="utf-8-sig"))
    request, = [run["result"] for run in runs if "rectangle" in run["result"]]
    lo, hi, width = map(Fraction, request["rectangle"])
    degree, limit = request["degree"], request["cutoff"]
    ctx.prec, ctx.cap = request["bits"], degree + 1
    radius = rational(str(width))
    middle = rational(str((lo + hi) / 2))
    anchor, center = acb(20, middle), acb(arb(1) / 2, middle)
    poly, powers, psi = prime_jet(anchor, limit, degree)
    tail = prime_tail(limit, psi)

    result = dict(rectangle=request["rectangle"], degree=degree, cutoff=limit,
                  bits=ctx.prec, prime_powers=powers, status="undecided")
    # The verifier needs only count and first moment. The second moment
    # of the original receipt does not enter this test.
    for sub in (2**k for k in range(9)):
        p = contour(poly, anchor, center, radius, rational(str((hi-lo)/2)),
                    tail, degree, sub)
        if p is None or p[0].real.unique_fmpz() != 2:
            continue
        if not all(v.imag.contains(0) for v in p[:2]):
            raise ArithmeticError("The symmetry of the moments is lost.")
        height = middle + p[1].real / 2
        # Rounding only proposes a disk. Its inclusion test is rigorous.
        level = round(float(height.mid()) / float(width)) * width
        t = rational(str(level))
        if abs(height - t) < radius:
            break
    else:
        return result

    result.update(count=2, subdivisions_per_block=sub, midpoint_height=height.str(16),
                  path_height=str(level), disk_radius=str(width), disks=[])
    # Overlapping zero-free disks carry a unique continuation once the
    # sign at Re(s)=2 is fixed. This horizontal chain lies above the pole.
    if not t > radius:
        return result
    x = Fraction(2)
    axis = Fraction(1, 2)
    root = None
    while True:
        disk = decide(poly, anchor, str(x), str(level), str(width), tail, degree)
        result["disks"].append(disk)
        if disk["count_with_multiplicity"] != 0:
            return result
        c = acb(rational(str(x)), t)
        local = poly(acb_poly([c - anchor, 1]))
        err = sum(truncation_errors(anchor, abs(c-anchor) + radius, tail, degree))
        pad = arb(0, err.upper())
        error = acb(pad, pad)
        fc = local[0] + error  # f(s) = (s-1) zeta(s)
        if root is None:
            # |zeta(2+it)-1| <= sum_{n>=2} n^-2 < 1, throughout Re(s)>=2.
            # The principal root here agrees with the Euler germ by continuity.
            root = (fc / (c-1)).sqrt()
        next_x = max(axis, x - width / 2)
        q = acb(rational(str(next_x)), height if x == axis else t)
        fq = local(q-c) + error
        ratio = fq / fc
        # Constant Rouché dominance puts all f(s) in a disk missing 0.
        # The difference of any two arguments in this disk is less than pi.
        if ratio.imag.contains(0) and not ratio.real > 0:
            return result
        root *= ratio.sqrt() * (c-1).sqrt() / (q-1).sqrt()
        if not root.is_finite() or not (root**2).overlaps(fq / (q-1)):
            raise ArithmeticError("The transport and the square are incompatible.")
        if x == axis:
            if root.contains(0) or fq.contains(0):
                return result
            result.update(status="midpoint_nonzero_no_root_on_whole_rectangle",
                          euler_root_at_midpoint=root.str(12),
                          zeta_at_midpoint=(fq / (q-1)).str(12))
            return result
        x = next_x


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
