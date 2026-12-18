"""Test a double zero and an exchanged pair on the same prime-computed disk."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
sys.path.insert(1, os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), '_library'))  # the shared library of 02_The_converse
from fractions import Fraction
import json

from flint import acb, arb, ctx

from lens import winding
from verify import EulerMaclaurin, rational


def receipt():
    ctx.prec = 160
    disk = {"sigma": "1/2", "height": "113/8", "radius": "1/8"}
    c = acb(rational(disk["sigma"]), rational(disk["height"]))
    radius = rational(disk["radius"])
    arcs = [lambda t: c + radius * acb(0, 2*arb.pi()*t).exp()]
    zeta = EulerMaclaurin().value

    def xi(s):
        return s*(s-1)/2 * (s/2).gamma() * (-s*arb.pi().log()/2).exp() * zeta(s)

    panels = (2048, 4096)
    base = winding(zeta, arcs, panels)
    square = winding(lambda s: xi(s)**2, arcs, panels)
    # Derive a positive rational perturbation from a boundary value. The
    # winding check below independently certifies its suitability on the disk.
    boundary = abs(xi(c + radius)).abs_lower()
    if not boundary > 0:
        raise ArithmeticError("boundary magnitude unresolved")
    eps = Fraction(1)
    while not rational(eps) < boundary/2:
        eps /= 2
    shifted = winding(lambda s: xi(s)**2 + rational(eps)**2, arcs, panels)
    if [base["count"], square["count"], shifted["count"]] != [1, 2, 2]:
        raise ArithmeticError("contour counts unresolved or unexpected")

    # The prefactor of zeta in xi is holomorphic and nonzero throughout D.
    # Thus xi² has exactly one distinct zero there, of order two. In contrast,
    # xi²+eps² is strictly positive on the critical line and mirror invariant.
    def copy(function, slot):
        order = {"xi^2": square["count"], "zeta": base["count"]}[function]
        return {"function": function, "disk": disk, "copy": slot, "order": order,
                "state": "fixed" if 0 <= slot < order else "absent"}

    return {"disk": disk, "zeta": base, "xi_squared": square,
            "epsilon": str(eps), "xi_squared_plus_epsilon_squared": {
                **shifted, "distinct_points": 2, "order_per_point": 1,
                "mirror_action": "exchange", "proof_on_the_line": "xi(t)^2 + epsilon^2 > 0 (xi real on the critical line)"},
            "requests": [copy("zeta", 1), copy("xi^2", 0), copy("xi^2", 1), copy("xi^2", 2)]}


if __name__ == "__main__":
    print(json.dumps(receipt(), ensure_ascii=True, indent=2))
