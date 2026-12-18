"""Decide the mirror action on a certified singleton by counting its intersection with its mirror."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import argparse
from fractions import Fraction
import json

from flint import acb, arb, ctx

from verify import BASE, EulerMaclaurin, ORDER, PANELS, certify_disk, rational


def winding(value, arcs, panel_counts=PANELS):
    # A half-plane containing the whole image of an arc supplies a continuous
    # argument whose total variation between the endpoints lies in (-pi,pi).
    # The principal argument of the endpoint ratio then gives its increment.
    for panels in panel_counts:
        angle = arb(0)
        for point in arcs:
            start = value(point(arb(0)))
            for j in range(panels):
                domain = arb(2*j+1, 1) / (2*panels)
                enclosure = value(point(domain))
                if enclosure.real.contains(0) and enclosure.imag.contains(0):
                    break
                end = value(point(arb(j+1)/panels))
                increment = (end/start).arg()
                if not increment.is_finite() or not abs(increment) < arb.pi():
                    break
                angle += increment
                start = end
            else:
                continue
            break
        else:
            integer = (angle/(2*arb.pi())).unique_fmpz()
            if integer is not None and integer >= 0:
                return {"count": int(integer), "panels_per_arc": panels}
    return {"count": None}


def lens_count(value, x, y, radius):
    d = abs(x-Fraction(1, 2))
    if d >= radius:
        return {"count": 0, "geometry": "empty open intersection"}
    r, height = rational(radius), rational(y)
    mid = rational("1/2")
    if not d:
        return winding(value, [lambda t: acb(mid,height) + r*(acb(0, 2*arb.pi()*t)).exp()])
    offset = rational(d)
    phi = (offset/r).acos()
    left = acb(mid-offset, height)
    right = acb(mid+offset, height)
    return winding(value, [
        lambda t: left + r*acb(0, (2*t-1)*phi).exp(),
        lambda t: right + r*acb(0, arb.pi() + (2*t-1)*phi).exp(),
    ])


def read_request(req):
    x, y, r = (Fraction(req[k]) for k in ("sigma", "height", "radius"))
    if not (y > r > 0 and x-r > 1-2*ORDER):
        raise ValueError("disk outside the configured Euler–Maclaurin domain")
    em = EulerMaclaurin()
    named = certify_disk(em, x, y, r)
    report = {"request": req, "disk": named, "fixity": "undecided"}
    if named["count"] == 0:
        report["fixity"] = "no_occurrence"
    if named["count"] == 1:
        lens = lens_count(em.value, x, y, r)
        report["lens"] = lens
        report["fixity"] = {0: "moved", 1: "fixed", None: "undecided"}[lens["count"]]
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id")
    parser.add_argument("--disk", nargs=3, metavar=("SIGMA", "HEIGHT", "RADIUS"))
    args = parser.parse_args()
    ctx.prec = 128
    if args.disk:
        request = {"id": args.id, **dict(zip(("sigma", "height", "radius"), args.disk))}
    else:
        rows = json.loads((BASE / "data" / "requests.json").read_bytes())
        request = next((row for row in rows if row["id"] == args.id), None)
        if request is None:
            parser.error("unknown request; supply --disk SIGMA HEIGHT RADIUS")
    print(json.dumps(read_request(request), ensure_ascii=True, indent=2))
