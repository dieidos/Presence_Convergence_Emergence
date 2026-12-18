"""How loose is the closed bound on the large circle?

    python circle_bound.py OUTPUT.json [POINTS]

For the hundred isolating verification rectangles of hundred_receipts.py, the anchor is a = 20 + i*mid and the
circle |s - a| = 32. The prover bounds |(s-1) zeta(s)| on it by large_circle_bound(a)
(Euler-Maclaurin of order 16). Here the maximum is also measured: |(s-1) zeta(s)| is
evaluated in ball arithmetic at POINTS points of the circle (default 2048) and the largest
upper bound is kept. A sampled maximum is a lower estimate of the true maximum, not a
certified one; it only says how loose the closed bound is.
"""
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(1, str(HERE.parent / "_library"))  # the shared library of 02_The_converse
from flint import acb, arb, ctx
from certify_cell_by_euler import large_circle_bound, rational


def main():
    out = Path(sys.argv[1])
    points = int(sys.argv[2]) if len(sys.argv) > 2 else 2048
    ctx.prec = 128
    ranks = json.loads((HERE / "practised_coverage/zero_numbers.json").read_text(encoding="utf-8"))
    rows = []
    for r in ranks:
        if r["zero_number"] > 100:
            continue
        lo, hi = (Fraction(x) for x in r["slice"])
        mid = (lo + hi) / 2
        anchor = acb(20, rational(mid))
        bound = large_circle_bound(anchor)
        best = arb(0)
        for k in range(points):
            s = anchor + 32 * acb(0, 2 * arb.pi() * k / points).exp()
            value = abs((s - 1) * s.zeta())
            if value.upper() > best.upper():
                best = arb(value.upper())
        ratio = bound / best
        rows.append({"zero_number": r["zero_number"], "anchor_height": str(mid), "closed_bound": bound.str(6, radius=False),
                     "measured_max": best.str(6, radius=False), "ratio": ratio.str(4, radius=False)})
        print(json.dumps(rows[-1]), flush=True)
    out.write_text(json.dumps({"points_per_circle": points, "radius": 32, "rows": rows}, ensure_ascii=False, indent=1),
                   encoding="utf-8")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
