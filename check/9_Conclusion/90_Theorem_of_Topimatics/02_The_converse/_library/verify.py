"""Count zeros in requested disks from prime logarithms, by a boundary Rouché test."""
import argparse
from fractions import Fraction
import json
from math import factorial
from pathlib import Path

from flint import acb, arb, ctx, fmpq


BASE = Path(__file__).resolve().parent
N = 64
ORDER = 8
PANELS = (64, 256, 1024)


def rational(value):
    f = Fraction(value)
    return arb(fmpq(f.numerator, f.denominator))


class EulerMaclaurin:
    def __init__(self, cutoff=N):
        self.cutoff = cutoff
        # Sieve first, then build log(n) only by adding prime logarithms.
        factors = list(range(cutoff + 1))
        for p in range(2, cutoff + 1):
            if factors[p] == p:
                for n in range(p * p, cutoff + 1, p):
                    if factors[n] == n:
                        factors[n] = p
        self.logs = [arb(0)] * (cutoff + 1)
        for n in range(2, cutoff + 1):
            p = factors[n]
            self.logs[n] = arb(n).log() if p == n else self.logs[p] + self.logs[n // p]
        self.coefficients = [arb.bernoulli(2*k) / factorial(2*k) for k in range(1, ORDER + 1)]

    def sum_and_error(self, s):
        cutoff = self.cutoff
        sigma = s.real
        if not sigma + 2*ORDER > 1:
            raise ValueError("Euler–Maclaurin remainder outside its domain")
        n_to_minus_s = (-s * self.logs[cutoff]).exp()
        main = sum(((-s * log_n).exp() for log_n in self.logs[1:cutoff]), acb(0))
        main += n_to_minus_s * (cutoff/(s-1) + rational("1/2"))
        rising = acb(1)
        for j in range(2*ORDER):
            rising *= s+j
            if j % 2 == 0:
                main += self.coefficients[j//2] * rising * n_to_minus_s / cutoff**(j+1)
        error = (4 * abs(rising) * ((1-sigma-2*ORDER)*self.logs[cutoff]).exp()
                 / ((2*arb.pi())**(2*ORDER) * (sigma+2*ORDER-1)))
        return main, error

    def value(self, s):
        main, error = self.sum_and_error(s)
        inflation = arb(0, error.upper())
        return main + acb(inflation, inflation)


def certify_disk(em, x, y, r, panels=PANELS):
    center = acb(rational(x), rational(y))
    radius = rational(r)
    if not radius > 0 or not abs(center - 1) > radius:
        raise ValueError("expected a positive disk disjoint from the pole")
    # Both comparison functions may be chosen heuristically. Only the enclosure
    # on every boundary arc decides whether the proposed zero count is valid.
    constant = em.value(center).mid()
    step = rational("1/64")
    slope = ((em.value(center + step) - em.value(center - step)) / (2*step)).mid()
    for count, a, modulus in ((1, slope, abs(slope)*radius), (0, constant, abs(constant))):
        if not modulus > 0:
            continue
        for n in panels:
            margin = modulus.lower()
            for j in range(n):
                turns = arb(2*j+1, 1) / n
                sine, cosine = (turns*arb.pi()).sin_cos()
                offset = radius*acb(cosine, sine)
                error = abs(em.value(center + offset) - (a*offset if count == 1 else a))
                slack = (modulus-error).lower()
                if not slack > 0:
                    break
                margin = margin.min(slack)
            else:
                # Round *down* to a reproducible dyadic lower bound.
                return {"count": count, "arcs": n,
                        "margin_floor_2p30": int((margin*2**30).floor().unique_fmpz())}
    return {"count": None, "arcs_max": panels[-1]}


def certificate(req):
    inner = tuple(req[k] for k in ("sigma", "height", "radius"))
    x, y, r = map(Fraction, inner)
    if r <= 0:
        raise ValueError("expected a positive radius")
    needed = abs(x-Fraction(1, 2)) + r
    R = Fraction(1)
    while R < needed:
        R *= 2
    while R/2 >= needed:
        R /= 2
    outer = ("1/2", req["height"], str(R))
    if y <= R:
        raise ValueError("this upper half-plane experiment requires an envelope above the real axis")
    if Fraction(1, 2)-R <= 1-2*ORDER:
        raise ValueError("the envelope exceeds the Euler–Maclaurin domain at the configured order")
    em = EulerMaclaurin()
    named = certify_disk(em, *inner)
    stable = named.copy() if tuple(map(Fraction, outer)) == (x, y, r) else certify_disk(em, *outer)
    stable.update(dict(zip(("sigma", "height", "radius"), outer)))
    state = "undecided"
    if named["count"] == stable["count"] == 1:
        state = "received"
    elif named["count"] == 0:
        state = "no_occurrence"
    return {"request": req, "state": state, "disk": named, "envelope": stable,
            "symmetry": "s -> 1-conj(s)", "precision_bits": ctx.prec, "N": N, "order": ORDER}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("id")
    parser.add_argument("--disk", nargs=3, metavar=("SIGMA", "HEIGHT", "RADIUS"),
                        help="use a fresh rational disk supplied by the caller")
    args = parser.parse_args()
    ctx.prec = 128
    if args.disk:
        req = {"id": args.id, **dict(zip(("sigma", "height", "radius"), args.disk))}
    else:
        rows = json.loads((BASE / "data" / "requests.json").read_bytes())
        matches = [row for row in rows if row["id"] == args.id]
        if len(matches) != 1:
            parser.error("unknown request; supply --disk SIGMA HEIGHT RADIUS")
        req = matches[0]
    try:
        report = certificate(req)
    except (ValueError, ZeroDivisionError) as err:
        parser.error(str(err))
    print(json.dumps(report, ensure_ascii=True, indent=2))
