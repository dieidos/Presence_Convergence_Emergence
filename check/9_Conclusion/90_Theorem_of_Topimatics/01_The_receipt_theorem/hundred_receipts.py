"""One isolating piece per zero, zero numbers A to B (default 1 to 100), for the Lean reader; and its derivative twin.

    python hundred_receipts.py FOLDER [A B]

Each verification rectangle is the slice of count 1 that the practised coverage found for that zero
(practised_coverage/zero_numbers.json): half-width 1/8, bottom and top rational, a single
cut at the top. No table of zeros is used. Two pieces per zero:
  - f = (s-1) zeta(s), scale 2^48, with pi_low and pi_high bracketing 1/(2 pi) from pi
    truncated to 30 decimals; expected count 1;
  - f' = d/ds[(s-1) zeta(s)], scale 2^48, without pi fields; expected count 0 (simple zero).
The degree of the jet is the one the coverage chose for that height (prime powers up to
200000). Every piece is checked by the public verifier. Writes the pieces and receipts.json.
"""
import csv
import hashlib
import json
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent / '02_The_converse' / '_library')]
import generic_piece as pg

DERIVATIVE = "d/ds[(s-1)*zeta(s)]"


def main():
    out = Path(sys.argv[1]); out.mkdir(parents=True, exist_ok=True)
    first, last = (int(sys.argv[2]), int(sys.argv[3])) if len(sys.argv) > 3 else (1, 100)
    ranks = json.loads((HERE.parent / "02_The_converse" / "03_Practised_coverage" / "practised_coverage" / "zero_numbers.json").read_text(encoding="utf-8"))
    table = HERE.parent / "02_The_converse" / "03_Practised_coverage" / "practised_coverage" / "contours.csv"
    degree_at = {row["top"]: int(row["degree"]) for row in csv.DictReader(table.open(encoding="utf-8"))}
    summary = []
    for r in ranks:
        if not first <= r["zero_number"] <= last:
            continue
        lo, hi = r["slice"]
        mandate = {"half_width": "1/8", "bottom": lo, "top": hi, "cuts": [hi], "blocks_per_side": pg.BLOCKS}
        row = {"zero_number": r["zero_number"], "verification_rectangle": mandate, "degree": degree_at[hi]}
        for name, function, digits in (("f", pg.BASE, 30), ("f_prime", DERIVATIVE, None)):
            start = time.perf_counter()
            pg.set_jet(degree_at[hi], None, max(384, 3 * degree_at[hi]))
            pg.set_pi(digits)
            try:
                piece = pg.generate(mandate, function=function, scale=2 ** 48)
                raw = json.dumps(piece, ensure_ascii=False, separators=(",", ":")).encode("utf-8")
                path = out / f"zero_{r['zero_number']:03d}_{name}.json"
                path.write_bytes(raw)
                counts = pg.verify(json.loads(raw))
                row[name] = {"state": "accepted", "count": counts[0], "file": path.name,
                             "sha256": hashlib.sha256(raw).hexdigest(),
                             "subdivisions": piece["contours"][0]["subdivisions"]}
            except ValueError as error:
                row[name] = {"state": "undecided", "reason": str(error)[:120]}
            finally:
                pg.set_pi(None)
            row[name]["seconds"] = round(time.perf_counter() - start, 2)
        summary.append(row)
        print(json.dumps({"zero_number": row["zero_number"], "f": row["f"].get("count"), "f_prime": row["f_prime"].get("count")}),
              flush=True)
        (out / "receipts.json").write_text(json.dumps(summary, ensure_ascii=False, indent=1), encoding="utf-8")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
