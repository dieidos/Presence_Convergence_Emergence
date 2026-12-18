"""Produce or check a contour piece for any verification rectangle (and its cuts), from prime powers.

    python generic_piece.py emit PIECE.json HALF_WIDTH BOTTOM TOP CUT [CUT ...]
    python generic_piece.py verify PIECE.json

The verification rectangle is three exact rationals (half-width around 1/2, bottom, top) and an increasing
list of cuts in (bottom, top]; the last cut is the top. For each cut, the piece tabulates the
boundary of [1/2-w, 1/2+w] x [bottom, cut], counter-clockwise from the lower-left corner.
Each panel carries an outward box for f = (s-1) zeta(s), one for f', and the contribution to
the integral of f'/f divided by 2 pi i, as integers at scale 2^48.
"""
import argparse
import copy
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

from flint import acb, acb_poly, arb, ctx

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from certify_cell_by_euler import (large_circle_bound, prime_jet, prime_tail,
                                         rational, truncation_errors)
from cell_moments_by_euler import contour

SCALE = 2**48          # default; a piece states its own scale in the field `scale`

# The cuts that start at more than one subdivision: at one subdivision, a box of them is refused by the Lean kernel
# test (data/lean_subdivisions.json). The producers start there; verify reads back the subdivisions of each piece.
LEAN_START = {(r["function"], r["half_width"], r["bottom"], r["top"]): r["subdivisions"]
              for r in json.loads((HERE / "data" / "lean_subdivisions.json").read_text(encoding="utf-8"))} \
    if (HERE / "data" / "lean_subdivisions.json").exists() else {}


def set_scale(scale):
    """Every integer of a piece is a numerator over this scale, a power of two."""
    global SCALE
    if not (isinstance(scale, int) and scale > 1 and scale & (scale - 1) == 0):
        raise ValueError("invalid scale: a power of two is expected")
    SCALE = scale
BLOCKS = 16
DEGREE, CUTOFF, BITS = 120, 200000, 384
BUDGET = 1024


FUNCTIONS = {                       # name written in the piece -> (derivative order, squared)
    "(s-1)*zeta(s)": (0, False),
    "d/ds[(s-1)*zeta(s)]": (1, False),
    "((s-1)*zeta(s))^2": (0, True),
    "d/ds[((s-1)*zeta(s))^2]": (1, True),
}
BASE = "(s-1)*zeta(s)"


def contour_of(function, poly, anchor, center, half_width, half_height, tail, subdivisions, record_panel):
    """Winding number of f = (s-1) zeta(s), of its derivative, of its square, or of the
    derivative of its square, as a ball; None if a box of the counted function meets zero.

    The jet error E is taken on the rectangle enlarged by 1/2. Cauchy estimates on discs of
    radius 1/2 bound the error of the first, second and third derivatives of the jet by
    2E, 8E and 48E on the rectangle itself."""
    order, squared = FUNCTIONS[function]
    corners = [acb(x * half_width, y * half_height) for x, y in [(-1, -1), (1, -1), (1, 1), (-1, 1)]]
    length = max(abs(center + z - anchor).upper() for z in corners)
    error = sum(truncation_errors(anchor, length + arb(1) / 2, tail, DEGREE))
    pads = [arb(0, (error * k).upper()) for k in (1, 2, 8, 48)]
    total = acb(0)
    for left, right in zip(corners, corners[1:] + corners[:1]):
        for k in range(BLOCKS):
            step = (right - left) / BLOCKS
            mid = left + (k + arb(1) / 2) * step
            ps = [poly(acb_poly([center + mid - anchor, 1]))]
            for _ in range(3):
                ps.append(ps[-1].derivative())
            dz = step / subdivisions
            for j in range(subdivisions):
                t = (j + arb(1) / 2 + arb(0, arb(1) / 2)) / subdivisions - arb(1) / 2
                f0, f1, f2, f3 = (q(t * step) + acb(pad, pad) for q, pad in zip(ps, pads))
                if not squared:
                    g, gp = (f0, f1) if order == 0 else (f1, f2)
                elif order == 0:
                    g, gp = f0 * f0, 2 * f0 * f1
                else:
                    g, gp = 2 * f0 * f1, 2 * f1 * f1 + 2 * f0 * f2
                if g.contains(0):
                    return None
                value = dz * gp / g / (2 * arb.pi() * acb(0, 1))
                record_panel(g, gp, value)
                total += value
    return total


def bounds(ball):
    lo = (ball.lower() * SCALE).floor().unique_fmpz()
    hi = (ball.upper() * SCALE).ceil().unique_fmpz()
    if lo is None or hi is None:
        raise ArithmeticError("unresolved outward rounding")
    return [int(lo), int(hi)]


def box(value):
    return bounds(value.real) + bounds(value.imag)


# Slack of the boxes of f and f': on each component, 2 % of its width plus 2^-40
# in absolute value, added on both sides and rounded outward at the scale. Arb is the prover and is
# slightly generous, so that the kernel's proved enclosure, a little coarser, still falls inside.
# The contribution box is not widened: the receiver recomputes the contributions from f and f'.
SLACK_RELATIVE = Fraction(1, 50)
SLACK_ABSOLUTE_LOG2 = -40


def slack(b):
    """The box b = [reLo, reHi, imLo, imHi] (integers at the scale), widened by the slack."""
    out = []
    for lo, hi in ((b[0], b[1]), (b[2], b[3])):
        pad = -((-(hi - lo) * SLACK_RELATIVE.numerator) // SLACK_RELATIVE.denominator)   # ceil(2 % of the width)
        pad += -((-SCALE) // 2 ** -SLACK_ABSOLUTE_LOG2)                                    # ceil(2^-40 at the scale)
        out += [lo - pad, hi + pad]
    return out


def read_mandate(m):
    w, lo, hi = (Fraction(m[k]) for k in ("half_width", "bottom", "top"))
    cuts = [Fraction(c) for c in m["cuts"]]
    if not (0 < w <= 1 and 0 < lo < hi and cuts and cuts[-1] == hi
            and all(a < b for a, b in zip([lo] + cuts, cuts)) and m["blocks_per_side"] == BLOCKS):
        raise ValueError("invalid verification rectangle")
    return w, lo, hi, cuts


# --- The verifier's own recomputation, in exact rationals -------------------------------
# Replica of the Lean reader (qBound, snap, sumQBound): from the boxes of f and f' alone,
# without the archived contributions. A piece is only emitted, and only accepted, when this
# recomputation isolates the count: the prover must not stop on a weaker test than the
# verifier applies.
_INV2PI = (Fraction(1) / (2 * Fraction(31416, 10000)), Fraction(1) / (2 * Fraction(31415, 10000)))
PI_FIELDS = None    # None: the reader's fixed bracket above, no field written (pieces up to 2026-11-20)


def pi_bracket(digits):
    """Bracket of 1/(2 pi) from pi truncated to `digits` decimals: the piece states it in the
    fields pi_low and pi_high, and the reader takes it as given (a premise, like the boxes)."""
    saved, ctx.prec = ctx.prec, max(ctx.prec, 4 * digits + 64)
    try:
        low = Fraction(int((arb.pi() * 10 ** digits).floor().unique_fmpz()), 10 ** digits)
    finally:
        ctx.prec = saved
    return (1 / (2 * (low + Fraction(1, 10 ** digits))), 1 / (2 * low))


def set_jet(degree=None, cutoff=None, bits=None):
    """Degree of the jet, prime cutoff and working bits; the piece states all three."""
    global DEGREE, CUTOFF, BITS
    DEGREE = 120 if degree is None else degree
    CUTOFF = 200000 if cutoff is None else cutoff
    BITS = 384 if bits is None else bits


def set_pi(digits):
    global PI_FIELDS
    PI_FIELDS = None if digits is None else pi_bracket(digits)


def check_pi(bracket):
    """The bracket must hold 1/(2 pi), checked in ball arithmetic."""
    saved, ctx.prec = ctx.prec, max(ctx.prec, 4 * max(len(str(b.denominator)) for b in bracket) + 64)
    try:
        inv = 1 / (2 * arb.pi())
        lo, hi = (arb(b.numerator) / b.denominator for b in bracket)
        ok = lo < inv and inv < hi
    finally:
        ctx.prec = saved
    if not ok:
        raise ValueError("wrong bracket of 1/(2 pi)")


def _mul(a, b):
    c = (a[0] * b[0], a[1] * b[0], a[0] * b[1], a[1] * b[1])
    return (min(c), max(c))


def _add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def _sq(a):
    m = _mul(a, a)
    return (max(Fraction(0), m[0]), m[1])


def receiver_sum(record, width, low):
    """Interval the verifier obtains for the count of one table, or None if a box of f
    does not exclude zero in its sense."""
    top, n = Fraction(record["top"]), BLOCKS * record["subdivisions"]
    dx, dy = 2 * width / n, (top - low) / n
    flows = [(dx, Fraction(0))] * n + [(Fraction(0), dy)] * n         + [(-dx, Fraction(0))] * n + [(Fraction(0), -dy)] * n
    total = (Fraction(0), Fraction(0))
    for (v, d, _), (fr, fi) in zip(record["panels"], flows):
        a, b = (Fraction(v[0], SCALE), Fraction(v[1], SCALE)), (Fraction(v[2], SCALE), Fraction(v[3], SCALE))
        x, y = (Fraction(d[0], SCALE), Fraction(d[1], SCALE)), (Fraction(d[2], SCALE), Fraction(d[3], SCALE))
        den = _add(_sq(a), _sq(b))
        if den[0] <= 0:
            return None
        dot = _add(_mul(x, a), _mul(y, b))
        yb = _mul(x, b)
        cross = _add(_mul(y, a), (-yb[1], -yb[0]))
        ori = _add(_mul((fr, fr), cross), _mul((fi, fi), dot))
        q = _mul(_mul(ori, (1 / den[1], 1 / den[0])), PI_FIELDS or _INV2PI)
        total = _add(total, (Fraction((q[0] * SCALE).__floor__(), SCALE),
                             Fraction((q[1] * SCALE).__ceil__(), SCALE)))
    return total


def recompute_contributions(record, width, low):
    """Contribution boxes of the panels recomputed from the (widened) boxes of f and f', by the verifier's
    formula, rounded outward at the scale: real part as in receiver_sum, imaginary part by the same algebra
    The archived contributions are then exactly what the reader recomputes."""
    top, n = Fraction(record["top"]), BLOCKS * record["subdivisions"]
    dx, dy = 2 * width / n, (top - low) / n
    flows = [(dx, Fraction(0))] * n + [(Fraction(0), dy)] * n + [(-dx, Fraction(0))] * n + [(Fraction(0), -dy)] * n
    inv = PI_FIELDS or _INV2PI
    for row, (fr, fi) in zip(record["panels"], flows):
        v, d = row[0], row[1]
        a, b = (Fraction(v[0], SCALE), Fraction(v[1], SCALE)), (Fraction(v[2], SCALE), Fraction(v[3], SCALE))
        x, y = (Fraction(d[0], SCALE), Fraction(d[1], SCALE)), (Fraction(d[2], SCALE), Fraction(d[3], SCALE))
        den = _add(_sq(a), _sq(b))
        dot = _add(_mul(x, a), _mul(y, b))
        yb = _mul(x, b)
        cross = _add(_mul(y, a), (-yb[1], -yb[0]))
        ori = _add(_mul((fr, fr), cross), _mul((fi, fi), dot))
        fic = _mul((fi, fi), cross)
        real = _add(_mul((fr, fr), dot), (-fic[1], -fic[0]))
        q = _mul(_mul(ori, (1 / den[1], 1 / den[0])), inv)
        im = _mul(_mul((-real[1], -real[0]), (1 / den[1], 1 / den[0])), inv)
        row[2] = [(q[0] * SCALE).__floor__(), (q[1] * SCALE).__ceil__(),
                  (im[0] * SCALE).__floor__(), (im[1] * SCALE).__ceil__()]
    return record


KERNEL_CHECKED = {BASE: False, "d/ds[(s-1)*zeta(s)]": True}   # function -> derivative flag of the kernel's test


def kernel_accepts(function, width, low, record):
    """The boxes of f and f' must also pass the kernel's test of VerifyBoxes (kernel_boxes_reference.py, the
    Python reference of the Lean verifier): the producer does not stop on a weaker test than the verifier.
    Functions outside VerifyBoxes (squares) are not concerned."""
    if function not in KERNEL_CHECKED:
        return True
    import kernel_boxes_reference as kernel
    return kernel.contour_holds(KERNEL_CHECKED[function], width, low, record["top"], BLOCKS,
                                record["subdivisions"], record["panels"], SCALE)


def receiver_isolates(record, width, low):
    total, count = receiver_sum(record, width, low), record["count"]
    return total is not None and count - 1 < total[0] <= count <= total[1] < count + 1


def sum_and_check(record):
    rows, count = record["panels"], record["count"]
    if len(rows) != 4 * BLOCKS * record["subdivisions"]:
        raise ValueError("incomplete contour")
    total = [0] * 4
    for row in rows:
        for rect in row:
            if (len(rect) != 4 or any(type(n) != int for n in rect)
                    or rect[0] > rect[1] or rect[2] > rect[3]):
                raise ValueError("invalid enclosure")
        f, _derivative, contribution = row
        if f[0] <= 0 <= f[1] and f[2] <= 0 <= f[3]:
            raise ValueError("boundary not separated from zero")
        total = [x + y for x, y in zip(total, contribution)]
    lo, hi, im_lo, im_hi = total
    if not ((count - 1) * SCALE < lo <= count * SCALE <= hi < (count + 1) * SCALE
            and im_lo <= 0 <= im_hi):
        raise ValueError("contour integer not isolated")
    return total


def generate(mandate, costs=None, function=BASE, scale=None, start_at=None):
    """`start_at`: optional {cut: first number of subdivisions to try}; doubling as usual from there."""
    if scale is not None:
        set_scale(scale)
    w, lo, hi, cuts = read_mandate(mandate)
    ctx.prec, ctx.cap = BITS, DEGREE + 1
    mid = (lo + hi) / 2
    anchor = acb(20, rational(mid))
    start = time.perf_counter()
    poly, powers, psi = prime_jet(anchor, CUTOFF, DEGREE)
    tail = prime_tail(CUTOFF, psi)
    jet_seconds = time.perf_counter() - start
    records = []
    for top in cuts:
        start = time.perf_counter()
        n = (start_at or {}).get(str(top)) or LEAN_START.get((function, str(w), str(lo), str(top)), 1)
        done, computed, tried = None, 0, []
        while n <= BUDGET and done is None:
            rows = []
            tried.append(n)
            keep = lambda f, fp, v, rows=rows: rows.append([slack(box(f)), slack(box(fp)), box(v)])
            centre = acb(rational(Fraction(1, 2)), rational((lo + top) / 2))
            if function == BASE:
                moments = contour(poly, anchor, centre, rational(w), rational((top - lo) / 2),
                                  tail, DEGREE, n, record_panel=keep)
                winding = None if moments is None else moments[0]
            else:
                winding = contour_of(function, poly, anchor, centre, rational(w),
                                     rational((top - lo) / 2), tail, n, keep)
            computed += len(rows)
            count = None if winding is None else winding.real.unique_fmpz()
            candidate = None if count is None else {
                "bottom": str(lo), "top": str(top), "subdivisions": n,
                "count": int(count), "panels": rows}
            if candidate is not None and receiver_isolates(candidate, w, lo) and kernel_accepts(function, w, lo, candidate):
                done = candidate
            else:
                n *= 2
        if done is None:
            raise ValueError(f"contour undecided at budget {BUDGET} for the cut {top}")
        recompute_contributions(done, w, lo)
        done["normalised_integral"] = sum_and_check(done)
        records.append(done)
        if costs is not None:
            costs.append({"cut": str(top), "subdivisions": n, "panels": len(done["panels"]),
                          "trials": tried, "panels_computed": computed,
                          "seconds": round(time.perf_counter() - start, 3)})
    if costs is not None:
        costs.insert(0, {"jet_seconds": round(jet_seconds, 3), "prime_powers": powers,
                         "large_circle_bound": large_circle_bound(anchor).str(6)})
    head = {"verification_rectangle": mandate, "scale": SCALE}
    if PI_FIELDS is not None:
        head.update(pi_low=str(PI_FIELDS[0]), pi_high=str(PI_FIELDS[1]))
    return {
        **head,
        "function_on_contour": function,
        "orientation": "counterclockwise_from_bottom_left_corner",
        "blocks_per_side": BLOCKS,
        "anchor": ["20", str(mid)],
        "small_radius": 9,
        "large_radius": 32,
        "degree": DEGREE,
        "prime_cutoff": CUTOFF,
        "bits": BITS,
        "prime_powers": powers,
        "contours": records,
    }


def verify(candidate):
    set_scale(candidate.get("scale", 2**48))
    set_jet(candidate.get("degree"), candidate.get("prime_cutoff"), candidate.get("bits"))
    global PI_FIELDS
    if "pi_low" in candidate or "pi_high" in candidate:
        PI_FIELDS = (Fraction(candidate["pi_low"]), Fraction(candidate["pi_high"]))
        check_pi(PI_FIELDS)
    else:
        PI_FIELDS = None
    function = candidate.get("function_on_contour", BASE)
    if function not in FUNCTIONS:
        raise ValueError("unknown function")
    # Recompute at the piece's own number of subdivisions, table by table: the budget is the
    # prover's choice, and the check must not depend on it (count_independent_of_budget).
    declared = {r["top"]: r["subdivisions"] for r in candidate["contours"]}
    rebuilt = generate(candidate["verification_rectangle"], function=function, start_at=declared)
    if json.dumps(candidate, sort_keys=True) != json.dumps(rebuilt, sort_keys=True):
        raise ValueError("piece differs from the recomputation from the verification rectangle")
    width, low = Fraction(candidate["verification_rectangle"]["half_width"]), Fraction(candidate["verification_rectangle"]["bottom"])
    for record in candidate["contours"]:
        if sum_and_check(record) != record["normalised_integral"]:
            raise ValueError("different sum")
        if not receiver_isolates(record, width, low):
            raise ValueError("the verifier's recomputation does not isolate the count")
    return [record["count"] for record in candidate["contours"]]


def refused(candidate):
    """Each altered copy must be refused; return the reasons."""
    def alter_box(c):
        c["contours"][0]["panels"][0][0][0] += 1

    def alter_derivative(c):
        c["contours"][-1]["panels"][3][1][1] += 1

    def alter_cut(c):
        c["verification_rectangle"]["cuts"][0] = str(Fraction(c["verification_rectangle"]["cuts"][0]) + Fraction(1, 64))

    def alter_width(c):
        c["verification_rectangle"]["half_width"] = str(Fraction(c["verification_rectangle"]["half_width"]) / 2)

    def alter_count(c):
        c["contours"][0]["count"] += 1

    def alter_pi(c):
        c["pi_low"] = str(Fraction(c["pi_high"]) * Fraction(1001, 1000))

    reasons = {}
    changes = [("box_of_f", alter_box), ("box_of_f_prime", alter_derivative),
               ("cut", alter_cut), ("half_width", alter_width), ("count", alter_count)]
    if "pi_low" in candidate:
        changes.append(("pi_bracket", alter_pi))
    for name, change in changes:
        altered = copy.deepcopy(candidate)
        change(altered)
        try:
            verify(altered)
        except ValueError as error:
            reasons[name] = str(error)
        else:
            raise AssertionError(f"alteration accepted: {name}")
    return reasons


if __name__ == "__main__":
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument("mode", choices=["emit", "verify"])
    cmd.add_argument("piece", type=Path)
    cmd.add_argument("mandate", nargs="*", help="verification rectangle: half-width, bottom, top, then the cuts")
    cmd.add_argument("--no-refusals", action="store_true", help="skip the negative controls")
    cmd.add_argument("--scale", type=int, default=48, help="scale of the integers, as a power of two (48 by default)")
    cmd.add_argument("--degree", type=int, default=None, help="degree of the jet (120 by default)")
    cmd.add_argument("--primes", type=int, default=None, help="cutoff in prime powers (200000 by default)")
    cmd.add_argument("--bits", type=int, default=None, help="working precision (384 by default)")
    cmd.add_argument("--pi", type=int, default=None,
                     help="write pi_low and pi_high, a bracket of 1/(2 pi) from pi truncated to this number of decimals")
    cmd.add_argument("--function", default=BASE, choices=sorted(FUNCTIONS),
                     help="function counted on the contour")
    args = cmd.parse_args()
    if args.mode == "emit":
        if len(args.mandate) < 4:
            cmd.error("give the half-width, the bottom, the top and at least one cut")
        w, lo, hi, *cuts = args.mandate
        mandate = {"half_width": w, "bottom": lo, "top": hi, "cuts": cuts,
                   "blocks_per_side": BLOCKS}
        costs = []
        set_pi(args.pi)
        set_jet(args.degree, args.primes, args.bits)
        piece = generate(mandate, costs, args.function, 2 ** args.scale)
        with args.piece.open("x", encoding="utf-8") as out:
            json.dump(piece, out, ensure_ascii=False, separators=(",", ":"))
        print(json.dumps({"counts": [r["count"] for r in piece["contours"]], "cost": costs},
                         ensure_ascii=False))
    else:
        piece = json.loads(args.piece.read_bytes())
        counts = verify(piece)
        report = {"counts": counts}
        if not args.no_refusals:
            report["refusals"] = refused(piece)
        print(json.dumps(report, ensure_ascii=False))
