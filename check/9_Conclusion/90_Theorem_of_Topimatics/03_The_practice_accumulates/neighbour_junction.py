"""Answer a neighbouring verification rectangle from a received contour piece, by inherited counts.

    python neighbour_junction.py RECEIPT.json SHA256_OF_RECEIPT HALF_WIDTH BOTTOM TOP CUT [CUT ...]
    python neighbour_junction.py --no-receipt HALF_WIDTH BASE BOTTOM TOP CUT [CUT ...]

With a receipt: the request is the cell between BOTTOM and TOP; the receipt must lie in the
same strip and end exactly at BOTTOM. The receipt is checked (fingerprint, exact resummation of its tables, geometry) and
is not recomputed. New contours start from the receipt's base. Slice counts come from
subtraction; a mirror-stable slice of count one has its occurrence fixed.

Without a receipt: the same new contours from BASE, and whatever follows from them alone.
"""
import os, sys; sys.path[:0] = [os.path.dirname(os.path.abspath(__file__)), os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '02_The_converse', '_library')]  # local modules under python -I
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

from generic_piece import BLOCKS, generate, receiver_isolates, sum_and_check


def refuse(reason):
    print(json.dumps({"state": "refusal", "reason": reason}, ensure_ascii=False))
    sys.exit(2)


def contours(width, base, top, cuts):
    start = time.perf_counter()
    piece = generate({"half_width": str(width), "bottom": str(base), "top": str(top),
                      "cuts": [str(c) for c in cuts], "blocks_per_side": BLOCKS})
    seconds = round(time.perf_counter() - start, 2)
    return ([(Fraction(r["top"]), r["count"], len(r["panels"])) for r in piece["contours"]],
            seconds)


def conclude(known, low):
    """known: sorted list of (height, cumulative count from the base). Slices above `low`."""
    slices, blessed = [], True
    for (h0, n0), (h1, n1) in zip(known, known[1:]):
        if h1 <= low:
            continue
        inside = h0 >= low
        count = n1 - n0
        verdict = ("fixed" if count == 1 else "empty" if count == 0
                   else "at least one fixed occurrence" if count % 2 else "not concluded")
        if not inside or count > 1:
            blessed = False
        slices.append({"from": str(h0), "to": str(h1), "count": count,
                       "in_request": inside, "conclusion": verdict})
    return slices, blessed


def circulation(base, rows):
    """Circulation of counts: what circulates is a difference, what is kept is the total.

    rows: (height, count, origin, source) with origin "inherited" or "computed". Returns the block
    written in the receipt, or raises ValueError. Three checks:
      1. counts start at zero on the base, never decrease with height, and the differences
         add up to the total;
      2. an inherited count names the verified receipt it comes from;
      3. no height is used twice, so no count serves two slices.
    """
    seen, ordered = {}, []
    for height, count, origin, source in sorted(rows, key=lambda r: r[0]):
        if origin not in ("inherited", "computed"):
            raise ValueError("unknown origin")
        if origin == "inherited" and not (isinstance(source, str) and len(source) == 64):
            raise ValueError("inherited count without a verified receipt")
        if height in seen:
            raise ValueError("a count is used twice at the same height")
        if height <= base:
            raise ValueError("count taken below the base")
        seen[height] = count
        ordered.append((height, count, origin, source))
    previous_height, previous, parts = base, 0, []
    for height, count, origin, source in ordered:
        if count < previous:
            raise ValueError("decreasing counts: the total is not conserved")
        parts.append({"from": str(previous_height), "to": str(height), "difference": count - previous})
        previous_height, previous = height, count
    total = ordered[-1][1] if ordered else 0
    if sum(part["difference"] for part in parts) != total:
        raise ValueError("the differences do not give back the total")
    return {
        "rule": "the count of a parent is the sum of the counts of its slices; "
                "an inherited count circulates as a difference",
        "base": str(base),
        "counts": [{"height": str(h), "count": n, "origin": o, "source": src}
                   for h, n, o, src in ordered],
        "differences": parts,
        "total": total,
    }


def main():
    sys.stdout.reconfigure(encoding="utf-8")     # receipts are UTF-8 whatever the console
    args = sys.argv[1:]
    if args[0] == "--no-receipt":
        width, base, low, top, *cuts = map(Fraction, args[1:])
        known, inherited, ledger = [(base, 0)], None, []
    else:
        path, digest, *request = args
        asked_width, asked_low, top, *cuts = map(Fraction, request)
        raw = Path(path).read_bytes()
        if hashlib.sha256(raw).hexdigest() != digest:
            refuse("different receipt fingerprint")
        piece = json.loads(raw)
        mandate = piece["verification_rectangle"]
        width, base, low = (Fraction(mandate[k]) for k in ("half_width", "bottom", "top"))
        if width != asked_width:
            refuse("the receipt is not in the strip of the request")
        if low != asked_low:
            refuse("the top of the receipt is not the bottom of the request")
        try:
            for record in piece["contours"]:
                if sum_and_check(record) != record["normalised_integral"]:
                    raise ValueError("different sum")
                if not receiver_isolates(record, width, base):
                    raise ValueError("the verifier's recomputation does not isolate the count")
        except ValueError as error:
            refuse(f"receipt not verified: {error}")
        known = [(base, 0)] + [(Fraction(r["top"]), r["count"]) for r in piece["contours"]]
        inherited = {str(h): n for h, n in known[1:]}
        ledger = [(h, n, "inherited", digest) for h, n in known[1:]]
    if not (cuts and cuts[-1] == top and low < cuts[0]):
        refuse("invalid request")
    new, seconds = contours(width, base, top, cuts)
    ledger += [(h, n, "computed", f"contour from {base} to {h}, {p} panels") for h, n, p in new]
    try:
        flow = circulation(base, ledger)
    except ValueError as error:
        refuse(f"circulation of counts: {error}")
    known = [(base, 0)] + [(Fraction(c["height"]), c["count"]) for c in flow["counts"]]
    slices, blessed = conclude(known, low)
    print(json.dumps({
        "request": {"half_width": str(width), "bottom": str(low), "top": str(top)},
        "contour_base": str(base),
        "inherited_counts": inherited,
        "new_contours": [{"top": str(h), "count": n, "panels": p} for h, n, p in new],
        "circulation": flow,
        "slices": slices,
        "cell_blessed": blessed,
        "seconds": seconds,
    }, ensure_ascii=False))


if __name__ == "__main__":
    main()
