"""The practised coverage, zero by zero, with three invariants of a converging procedure (lambda, T_eps, delta*).

    python practised_coverage.py FOLDER [TOP]

Protocol: written before the run and kept with the engine results. Heights from 10 to TOP
(default 238) are tiled by verification rectangles of height 2 and
half-width 1/8, counted from the prime powers by the public prover (no table of zeros).
A verification rectangle of count >= 2 gets cuts at quarters, then eighths. For every accepted contour:
spans of the verifier's recomputed sum at each doubling, T_eps, lambda, delta* (Aitken on
the last three spans, one extra doubling being computed), the smallest scale 2^k that still
isolates, panels, time, the margin of |f| on the boxes, and - read afterwards with mpmath,
outside the certified computation - the distance of the contour to the nearest zero.
Writes contours.jsonl, zero_numbers.json and summary.json.
"""
import json
import math
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parent / "_library"))  # the shared library of 02_The_converse
from flint import acb, arb, ctx
from certify_cell_by_euler import prime_jet, prime_tail, rational, truncation_errors
from cell_moments_by_euler import contour
import generic_piece as pg

W = Fraction(1, 8)
BUDGET = 128
TOLERANCE = arb(5) / 100


def jet_for(lo, hi):
    mid = (lo + hi) / 2
    anchor = acb(20, rational(mid))
    corners = [acb(rational(Fraction(1, 2) + x * W), rational(mid + y * (hi - lo) / 2))
               for x in (-1, 1) for y in (-1, 1)]
    length = max(abs(c - anchor) for c in corners) + arb(1) / 2
    for cutoff in (200000, 10**6):
        for degree in range(80, 401, 10):
            ctx.prec = 256
            tail = arb(cutoff) ** (-10) / 10
            if sum(truncation_errors(anchor, length, tail, degree)).upper() <= TOLERANCE.upper():
                ctx.prec, ctx.cap = max(384, 3 * degree), degree + 1
                start = time.perf_counter()
                poly, powers, psi = prime_jet(anchor, cutoff, degree)
                return {"anchor": anchor, "poly": poly, "tail": prime_tail(cutoff, psi), "degree": degree,
                        "prime_cutoff_X": cutoff, "jet_seconds": round(time.perf_counter() - start, 2)}
    raise ValueError("no degree below 400")


def attempt(jet, lo, top, n):
    rows = []
    keep = lambda f, fp, v: rows.append([pg.box(f), pg.box(fp), pg.box(v)])
    centre = acb(rational(Fraction(1, 2)), rational((lo + top) / 2))
    ctx.prec, ctx.cap = max(384, 3 * jet["degree"]), jet["degree"] + 1
    moments = contour(jet["poly"], jet["anchor"], centre, rational(W), rational((top - lo) / 2),
                      jet["tail"], jet["degree"], n, record_panel=keep)
    count = None if moments is None else moments[0].real.unique_fmpz()
    record = {"bottom": str(lo), "top": str(top), "subdivisions": n,
              "count": None if count is None else int(count), "panels": rows}
    total = pg.receiver_sum(record, W, lo) if moments is not None else None
    span = None if total is None else float(total[1] - total[0])
    isolates = record["count"] is not None and pg.receiver_isolates(record, W, lo)
    return record, span, isolates


def smallest_scale(record, lo):
    for k in range(47, 1, -1):
        shift = 2 ** (48 - k)
        coarse = dict(record, panels=[[[b[0] // shift, -((-b[1]) // shift), b[2] // shift, -((-b[3]) // shift)]
                                       for b in row] for row in record["panels"]])
        pg.SCALE = 2 ** k
        try:
            ok = pg.receiver_isolates(coarse, W, lo)
        finally:
            pg.SCALE = 2 ** 48
        if not ok:
            return k + 1
    return 2


def smallest_pi(record, lo):
    """Fewest decimals of pi whose bracket of 1/(2 pi) still lets the verifier isolate."""
    try:
        for digits in range(1, 16):
            pg.set_pi(digits)
            if pg.receiver_isolates(record, W, lo):
                return digits
        return None
    finally:
        pg.set_pi(None)


def margin_f(record):
    best = math.inf
    for f, _, _ in record["panels"]:
        dx = 0 if f[0] <= 0 <= f[1] else min(abs(f[0]), abs(f[1]))
        dy = 0 if f[2] <= 0 <= f[3] else min(abs(f[2]), abs(f[3]))
        best = min(best, math.hypot(dx, dy) / 2 ** 48)
    return best


def box_bounds(record, lo, top):
    """Read on the boxes: V = sum of |contribution| (upper bounds), min |f| (= margin_f) and
    sup |f'/f| on the boundary, plus the length of the boundary."""
    scale = 2 ** 48
    upper = lambda b: math.hypot(max(abs(b[0]), abs(b[1])), max(abs(b[2]), abs(b[3]))) / scale
    lower = lambda b: math.hypot(0 if b[0] <= 0 <= b[1] else min(abs(b[0]), abs(b[1])),
                                 0 if b[2] <= 0 <= b[3] else min(abs(b[2]), abs(b[3]))) / scale
    v = sum(upper(c) for _, _, c in record["panels"])
    sup_ratio = max(upper(d) / lower(f) for f, d, _ in record["panels"])
    length = float(2 * (2 * W + (top - lo)))
    return {"V": v, "sup_fp_over_f": sup_ratio, "length": length,
            "bound_V": length * sup_ratio / (2 * math.pi)}


def eta(lo, top, zeros):
    best = math.inf
    for g in zeros:
        d = min(abs(g - lo), abs(g - top))
        if lo <= g <= top:
            d = min(d, 0.125)
        best = min(best, d)
    return best


def measure(jet, lo, top, zeros):
    start, n, spans, computed = time.perf_counter(), 1, [], 0
    while n <= BUDGET:
        record, span, isolates = attempt(jet, lo, top, n)
        computed += len(record["panels"])
        spans.append(span)
        if isolates:
            _, extra, _ = attempt(jet, lo, top, 2 * n)
            spans.append(extra)
            good = [s for s in spans if s is not None]
            ratios = [b / a for a, b in zip(spans, spans[1:]) if a and b is not None]
            lam = math.exp(sum(math.log(r) for r in ratios) / len(ratios)) if ratios else None
            delta = None
            if len(good) >= 3:
                s1, s2, s3 = good[-3:]
                den = (s3 - s2) - (s2 - s1)
                delta = max(0.0, s3 - (s3 - s2) ** 2 / den) if den else s3
            return {"bottom": str(lo), "top": str(top), "count": record["count"], "state": "accepted",
                    "T_eps": len(spans) - 2, "subdivisions": n, "spans": spans, "lambda": lam,
                    "delta_star": delta, "min_scale_k": smallest_scale(record, lo),
                    "min_pi_decimals": smallest_pi(record, lo),
                    "panels": len(record["panels"]), "panels_computed": computed,
                    "margin_f": margin_f(record), "eta": eta(float(lo), float(top), zeros),
                    **box_bounds(record, lo, top),
                    "degree": jet["degree"], "prime_cutoff_X": jet["prime_cutoff_X"],
                    "seconds": round(time.perf_counter() - start, 2)}
        n *= 2
    return {"bottom": str(lo), "top": str(top), "state": "undecided", "spans": spans,
            "eta": eta(float(lo), float(top), zeros), "seconds": round(time.perf_counter() - start, 2)}


def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    top_all = Fraction(sys.argv[2]) if len(sys.argv) > 2 else Fraction(238)
    import mpmath
    zeros = [float(mpmath.zetazero(k).imag) for k in range(1, 130)]   # read afterwards, not certified
    log = (out / "contours.jsonl").open("w", encoding="utf-8")
    ranks, below, a = [], 0, Fraction(10)
    while a < top_all:
        b = a + 2
        jet = jet_for(a, b)
        row = None
        for _ in range(4):
            row = measure(jet, a, b, zeros); row["role"] = "block"
            log.write(json.dumps(row) + "\n"); log.flush()
            if row["state"] == "accepted":
                break
            b += Fraction(1, 16)
        if row["state"] != "accepted":
            raise SystemExit(f"block {a} undecided")
        counts = {a: 0, b: row["count"]}
        tops = {b: row}
        step = Fraction(1, 4)
        while any(counts[y] - counts[x] >= 2 for x, y in zip(sorted(counts), sorted(counts)[1:])) and step >= Fraction(1, 32):
            keys = sorted(counts)
            for x, y in zip(keys, keys[1:]):
                if counts[y] - counts[x] < 2:
                    continue
                c = x + step
                while c < y:
                    if c not in counts:
                        done = None
                        for shift in range(4):
                            cut = c + shift * Fraction(1, 64)
                            r = measure(jet, a, cut, zeros); r["role"] = "cut"
                            log.write(json.dumps(r) + "\n"); log.flush()
                            if r["state"] == "accepted":
                                done = (cut, r); break
                        if done:
                            counts[done[0]] = done[1]["count"]; tops[done[0]] = done[1]
                    c += step
            step /= 2
        keys = sorted(counts)
        for x, y in zip(keys, keys[1:]):
            k = counts[y] - counts[x]
            for j in range(k):
                ranks.append({"zero_number": below + counts[x] + j + 1, "slice": [str(x), str(y)],
                              "isolated": k == 1, "contour": {key: tops[y].get(key) for key in
                              ("T_eps", "lambda", "delta_star", "min_scale_k", "min_pi_decimals", "panels",
                               "panels_computed", "margin_f", "eta", "degree", "prime_cutoff_X", "seconds")}})
        below += row["count"]
        print(json.dumps({"block": [str(a), str(b)], "count": row["count"], "zero_numbers": below,
                          "degree": jet["degree"]}), flush=True)
        (out / "zero_numbers.json").write_text(json.dumps(ranks, indent=1), encoding="utf-8")
        a = b
    summary = {"zero_numbers": len(ranks), "isolated": sum(r["isolated"] for r in ranks), "height": str(a)}
    (out / "summary.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
    print(json.dumps(summary))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
