"""Pieces for "every zero of the band up to height T is on the line", read by the Lean reader.

    python up_to_height.py FOLDER [T]

(1) Wide pieces, half-width 5/8 (Re from -1/8 to 9/8, the whole critical strip): one on
[1/2, 14], then contiguous pieces of height 4 from 14 to T (default 238), each with a single
cut at its top.
(2) Fine cells, half-width 1/8, contiguous from 14 to T, each with count 0 or 1: the
consecutive cuts of the practised coverage (practised_coverage/contours.jsonl),
block by block, so that the base of each is the top of the previous one.
All pieces: scale 2^48, pi_low and pi_high from pi truncated to 30 decimals; the degree of the
jet is the smallest whose truncation error, bounded by Euler-Maclaurin of order 16, stays under
0.05 on the enlarged rectangle (prime powers up to 200000, or 10^6 if needed). Each piece is
checked by the public verifier. The sum of the fine counts is compared, wide piece by wide
piece, with the wide count. No table of zeros is used. Writes the pieces and band.json.
"""
import hashlib
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parent / "_library"))  # the shared library of 02_The_converse
from flint import acb, arb, ctx
from certify_cell_by_euler import rational, truncation_errors
import generic_piece as pg

TOLERANCE = arb(5) / 100


def settings(w, lo, hi):
    mid = (lo + hi) / 2
    anchor = acb(20, rational(mid))
    corners = [acb(rational(Fraction(1, 2) + x * w), rational(mid + y * (hi - lo) / 2))
               for x in (-1, 1) for y in (-1, 1)]
    ctx.prec = 256
    length = max(abs(c - anchor) for c in corners) + arb(1) / 2
    for cutoff in (200000, 10**6):
        for degree in range(80, 401, 10):
            tail = arb(cutoff) ** (-10) / 10
            if sum(truncation_errors(anchor, length, tail, degree)).upper() <= TOLERANCE.upper():
                return degree, cutoff
    raise ValueError("no setting below degree 400")


def produce(out, name, w, lo, hi):
    degree, cutoff = settings(w, lo, hi)
    mandate = {"half_width": str(w), "bottom": str(lo), "top": str(hi), "cuts": [str(hi)],
               "blocks_per_side": pg.BLOCKS}
    start = time.perf_counter()
    pg.set_jet(degree, cutoff, max(384, 3 * degree))
    pg.set_pi(30)
    try:
        piece = pg.generate(mandate, scale=2 ** 48)
        raw = json.dumps(piece, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
        (out / name).write_bytes(raw)
        count = pg.verify(json.loads(raw))[0]
        row = {"state": "accepted", "count": count, "sha256": hashlib.sha256(raw).hexdigest(),
               "subdivisions": piece["contours"][0]["subdivisions"]}
    except ValueError as error:
        row = {"state": "undecided", "reason": str(error)[:120]}
    finally:
        pg.set_pi(None)
    row.update({"file": name, "half_width": str(w), "bottom": str(lo), "top": str(hi),
                "degree": degree, "prime_cutoff_X": cutoff, "seconds": round(time.perf_counter() - start, 2)})
    print(json.dumps(row), flush=True)
    return row


def fine_slices(top):
    rows = [json.loads(l) for l in (HERE.parent / "03_Practised_coverage" / "practised_coverage" / "contours.jsonl").open(encoding="utf-8")]
    blocks = {}
    for r in rows:
        if r.get("state") != "accepted":
            continue
        blocks.setdefault(r["bottom"], {})[Fraction(r["top"])] = r["count"]
    slices = []
    for base in sorted(blocks, key=Fraction):
        b = Fraction(base)
        if b < 14 or b >= top:
            continue
        counts = {b: 0, **blocks[base]}
        keys = sorted(counts)
        for x, y in zip(keys, keys[1:]):
            slices.append((x, y, counts[y] - counts[x]))
    return slices


def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    top = Fraction(sys.argv[2]) if len(sys.argv) > 2 else Fraction(238)
    report = {"T": str(top), "wide_pieces": [], "fine_cells": []}
    report["wide_pieces"].append(produce(out, "wide_0000.5_0014.json", Fraction(5, 8), Fraction(1, 2), Fraction(14)))
    lo = Fraction(14)
    while lo < top:
        hi = min(lo + 4, top)
        report["wide_pieces"].append(produce(out, f"wide_{float(lo):06.1f}_{float(hi):06.1f}.json", Fraction(5, 8), lo, hi))
        lo = hi
        (out / "band.json").write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding="utf-8")
    slices = fine_slices(top)
    contiguous = all(a[1] == b[0] for a, b in zip(slices, slices[1:])) and slices[0][0] == 14 and slices[-1][1] == top
    report["fine_cells_contiguous"] = contiguous
    for k, (x, y, expected) in enumerate(slices):
        row = produce(out, f"fine_{k:03d}.json", Fraction(1, 8), x, y)
        row["expected_count"] = expected
        report["fine_cells"].append(row)
        (out / "band.json").write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding="utf-8")
    checks = []
    for w in report["wide_pieces"][1:]:
        a, b = Fraction(w["bottom"]), Fraction(w["top"])
        inside = [f for f in report["fine_cells"] if a <= Fraction(f["bottom"]) and Fraction(f["top"]) <= b]
        checks.append({"wide": [w["bottom"], w["top"]], "wide_count": w.get("count"),
                       "fine_sum": sum(f.get("count", 0) for f in inside),
                       "all_accepted": all(f["state"] == "accepted" for f in inside) and w["state"] == "accepted"})
    report["agreement"] = checks
    report["summary"] = {"wide_pieces": len(report["wide_pieces"]), "fine_cells": len(report["fine_cells"]),
                         "fine_cells_contiguous": contiguous,
                         "agreement_everywhere": all(c["all_accepted"] and c["wide_count"] == c["fine_sum"] for c in checks),
                         "bottom_count_0": report["wide_pieces"][0].get("count") == 0,
                         "zeros_up_to_T": sum(f.get("count", 0) for f in report["fine_cells"])}
    (out / "band.json").write_text(json.dumps(report, ensure_ascii=False, indent=1), encoding="utf-8")
    print(json.dumps(report["summary"]))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
