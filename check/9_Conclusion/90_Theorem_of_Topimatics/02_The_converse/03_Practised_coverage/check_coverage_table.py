"""Check that the per-contour table is an exact projection of the practised coverage.

    python check_coverage_table.py practised_coverage/contours.jsonl practised_coverage/contours.csv

hundred_receipts.py reads the degrees from the table; up_to_height.py and hundred_receipts.py read the
contours from contours.jsonl. The table must carry, row for row, the same bottom, top, count and degree.
Prints a JSON summary; exits with 1 on any difference.
"""
import csv
import json
import sys


def main(jsonl, table):
    contours = [json.loads(line) for line in open(jsonl, encoding="utf-8") if line.strip()]
    rows = list(csv.DictReader(open(table, encoding="utf-8")))
    gaps = [i for i, (r, c) in enumerate(zip(rows, contours))
            if (r["bottom"], r["top"], int(r["count"]), int(r["degree"])) != (c["bottom"], c["top"], c["count"], c["degree"])]
    same = len(rows) == len(contours) and not gaps
    print(json.dumps({"contours": len(contours), "table_rows": len(rows), "differences": gaps[:10], "projection": same}))
    return same


if __name__ == "__main__":
    sys.exit(0 if main(*sys.argv[1:3]) else 1)
