"""Compare the jet of zeta at the barycentre with the two traces of the contour 99–105."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
import json

from flint import acb, acb_poly, arb, ctx
from certify_cell_by_euler import prime_jet, prime_tail, truncation_errors
from cell_moments_by_euler import contour


def bounds(x):
    return [x.lower().str(14), x.upper().str(14)]


def jet_at_offset(poly, anchor, c, offset, tail, degree):
    mid = c + acb(0, offset.mid())
    arg = acb(0, offset - offset.mid())
    local = poly(acb_poly([mid-anchor, 1]))
    slack = arb(1)/4
    err = sum(truncation_errors(anchor, abs(mid-anchor)+abs(arg)+slack, tail, degree))
    pad, dp = arb(0, err.upper()), arb(0, (err/slack).upper())
    f = local(arg) + acb(pad,pad)
    fp = local.derivative()(arg) + acb(dp,dp)
    sm1 = mid+arg-1
    z = f/sm1
    zp = (fp-z)/sm1
    return z, zp


def main():
    degree, limit = 120, 200000
    ctx.prec, ctx.cap = 384, degree + 1
    anchor, c = acb(20, 102), acb(arb(1)/2, 102)
    width, height = arb(1)/4, arb(3)
    poly, n, psi = prime_jet(anchor, limit, degree)
    tail = prime_tail(limit, psi)
    rows = []
    for sub in (8, 16, 32, 64, 128, 256):
        p = contour(poly, anchor, c, width, height, tail, degree, sub)
        if p is None or p[0].real.unique_fmpz() != 2:
            continue
        if not all(v.imag.contains(0) for v in p):
            raise ArithmeticError("contour symmetry")
        offset = p[1].real/2
        delta = 2*p[2].real - p[1].real**2
        # Translate before interval evaluation. Cauchy bounds the error
        # on the derivative via the same larger disk as in contour().
        z, zp = jet_at_offset(poly, anchor, c, offset, tail, degree)
        rows.append(dict(subdivisions=sub,count=2,midpoint_height=str(102+offset),
                         delta_bounds=bounds(delta),
                         delta_excludes_zero=not delta.contains(0),
                         zeta_at_midpoint=dict(re=bounds(z.real), im=bounds(z.imag)),
                         zeta_prime_at_midpoint=dict(re=bounds(zp.real), im=bounds(zp.imag)),
                         value_excludes_zero=not z.contains(0),
                         derivative_excludes_zero=not zp.contains(0)))
        if not z.contains(0) and not zp.contains(0) and not delta.contains(0):
            break
    return dict(rectangle=["99","105","1/4"],degree=degree,cutoff=limit,
                bits=ctx.prec,prime_powers=n,attempts=rows)


if __name__ == "__main__":
    print(json.dumps(main(),indent=2))
